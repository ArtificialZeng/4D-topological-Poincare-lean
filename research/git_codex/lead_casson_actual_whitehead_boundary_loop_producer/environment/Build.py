#!/usr/bin/env python3
"""Build only imports reachable from the pinned producer in a private overlay."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import ctypes
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
PRIOR = ROOT.parent / "lead_casson_actual_whitehead_outer_compression"
OLD = json.loads((PRIOR / "environment/environment.json").read_text())
DG = Path(OLD["reference_source_root"])
LEAN = Path(OLD["lean"])
FORMAL = DG.parent / "formal"
OVERLAY = ROOT / "overlay"
BUILD = ROOT / "build"
REPAIRS = ROOT / "repairs"
PRODUCER = "DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.Moise252Producer"
CONSUMER = "WhiteheadBoundaryLoopProducer"
SIDES = "DifferentialGeometry.Topology.ThreeManifold.TorusCut.Sides"
REFERENCE_PIN = "fd2f07fba4c6c102ba626c59153ad98da8f0d442"
INTEGRATION_PIN = "ae9a70dac8"
SOURCE_ROOTS = [DG, *sorted((FORMAL / ".lake/packages").glob("*"))]
PREFIXES = ("DifferentialGeometry", "Mathlib")
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
CORE = LEAN.parent.parent / "lib/lean"
OLD_OVERLAY = PRIOR / "reference-objects"
ENV = os.environ.copy()
PATHS = [Path(x) for x in OLD["LEAN_PATH"].split(":")]
PATHS[PATHS.index(OLD_OVERLAY)] = OVERLAY
PATHS.insert(0, OVERLAY)
ENV["LEAN_PATH"] = os.pathsep.join(map(str, dict.fromkeys(PATHS)))
ENV["TMPDIR"] = str(ROOT / "tmp")
for key in ("LEAN_SYSROOT", "LEAN_SRC_PATH"):
    ENV.pop(key, None)
LIBPROC = ctypes.CDLL("/usr/lib/libproc.dylib", use_errno=True)
GET_USAGE = LIBPROC.proc_pid_rusage
GET_USAGE.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p]

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def write_json(p, value):
    p.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def git(cwd, *args):
    return subprocess.check_output(["git", "-C", str(cwd), *args])

def relative(module, suffix):
    return Path(*module.split(".")).with_suffix(suffix)

def artifact(module, paths):
    rel = relative(module, ".olean")
    for path in paths:
        if (path / rel).is_file():
            return path / rel
    return None

def copy_links():
    for prefix in PREFIXES:
        for src in (OLD_OVERLAY / prefix).rglob("*"):
            if not src.name.endswith(SUFFIXES) or not src.is_file():
                continue
            dest = OVERLAY / src.relative_to(OLD_OVERLAY)
            dest.parent.mkdir(parents=True, exist_ok=True)
            if not dest.is_symlink() and not dest.exists():
                dest.symlink_to(src.resolve())

def source_imports(p):
    # Lean headers and their comments precede any declaration.
    text = re.sub(r"/-.*?-/", "", p.read_text(), flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    imports = []
    for line in text.splitlines():
        if not line.strip() or line.strip() in ("prelude", "module"):
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([\w.]+)\s*", line)
        if not match:
            break
        imports.append(match[1])
    return imports

def git_blob_id(path):
    data = path.read_bytes()
    header = f"blob {len(data)}\0".encode()
    return hashlib.sha1(header + data).hexdigest()

def pinned_tree():
    tree = {}
    for line in git(DG, "ls-tree", "-r", REFERENCE_PIN, "DifferentialGeometry").decode().splitlines():
        info, path = line.split("\t")
        tree[path] = info.split()[2]
    return tree

def source_path(module):
    rel = relative(module, ".lean")
    for directory in [ROOT / "source", *SOURCE_ROOTS]:
        p = directory / rel
        if p.is_file():
            return directory, p
    return None, None

def run(module, directory, source):
    out = OVERLAY / relative(module, ".olean")
    assert not out.is_symlink(), out
    out.parent.mkdir(parents=True, exist_ok=True)
    log_dir = BUILD / "runs" / module
    log_dir.mkdir(parents=True, exist_ok=True)
    index = len(list(log_dir.glob("*.json"))) + 1
    log, snapshot = (log_dir / f"{index:03}.{suffix}" for suffix in ("log", "lean.txt"))
    snapshot.write_bytes(source.read_bytes())
    command = [str(LEAN), "-j1", "-M8192", "-DmaxHeartbeats=8000000",
               f"--root={directory}", str(source), "-o", str(out)]
    usage = (ctypes.c_uint64 * 32)()
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    begin = time.monotonic()
    peak = samples = 0
    guard = None
    with log.open("w") as f:
        child = subprocess.Popen(command, cwd=ROOT, env=ENV, stdout=f, stderr=subprocess.STDOUT)
        while True:
            pid, status, stats = os.wait4(child.pid, os.WNOHANG)
            if pid:
                break
            if GET_USAGE(child.pid, 2, ctypes.byref(usage)) == 0:
                peak = max(peak, usage[9])
                samples += 1
            if peak > 8 * 1024**3:
                guard = "RSS"
            elif time.monotonic() - begin > 240:
                guard = "TIME"
            if guard:
                child.kill()
                _, status, stats = os.wait4(child.pid, 0)
                break
            time.sleep(0.1)
    elapsed = time.monotonic() - begin
    peak = max(peak, stats.ru_maxrss)
    if not guard:
        guard = "RSS" if peak > 8 * 1024**3 else "TIME" if elapsed > 240 else (
            "NO_RSS_SAMPLES" if not samples else None)
    child.returncode = os.waitstatus_to_exitcode(status)
    code = 124 if guard else child.returncode
    source_before, source_after = digest(snapshot), digest(source)
    if source_before != source_after:
        code = 125
    rec = dict(module=module, command=command, source_sha256=source_before,
               source_sha256_after=source_after, started_at=started, wall_seconds=elapsed,
               peak_rss_bytes=peak, live_rss_samples=samples, guard=guard, exit_code=code,
               log_sha256=digest(log))
    if code == 0:
        rec["object_sha256"] = digest(out)
    write_json(log_dir / f"{index:03}.json", rec)
    print(f"{module}: {code} {elapsed:.1f}s {peak / 1024**3:.2f} GiB", flush=True)
    if code:
        print(log.read_text()[:3500], flush=True)
    return code

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--with-sides", action="store_true")
    parser.add_argument("--only", help="build the import closure of this exact module")
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    Path(ENV["TMPDIR"]).mkdir(exist_ok=True)
    BUILD.mkdir(exist_ok=True)
    assert git(ROOT, "rev-parse", "HEAD").decode().strip() == "16f684fd05c86248ab345ce6daf9c6602d7e13c6"
    assert git(DG, "rev-parse", "HEAD").decode().strip() == REFERENCE_PIN
    tree = pinned_tree()
    copy_links()
    nodes = {}
    def visit(module):
        if module in nodes:
            return
        obj = artifact(module, [*PATHS, CORE])
        directory, source = source_path(module)
        source_git = None
        if directory == DG:
            path = source.relative_to(DG).as_posix()
            source_git = git_blob_id(source)
        patch = REPAIRS / relative(module, ".lean")
        if patch.is_file():
            assert source
            directory, source = REPAIRS, patch
            if obj and (not obj.is_relative_to(OVERLAY) or obj.is_symlink()):
                obj = None
        if obj and obj.is_relative_to(OVERLAY) and not obj.is_symlink():
            runs = sorted((BUILD / "runs" / module).glob("*.json"))
            if not runs or (rec := json.loads(runs[-1].read_text()))["exit_code"] != 0 or (
                rec["source_sha256_after"] != digest(source) or rec.get("object_sha256") != digest(obj)
            ):
                obj = None
        # Track the full source graph even through hits. Inherited non-reference
        # project objects use the previous packet's own source-binding manifest.
        if not source:
            assert obj, f"Neither source nor object found for {module}"
            nodes[module] = dict(object=str(obj), imports=[])
            return
        deps = source_imports(source)
        node = dict(source=str(source), source_root=str(directory), imports=deps)
        if source_git:
            node.update(reference_git_blob=tree.get(path), original_git_blob=source_git)
        if obj:
            node["object"] = str(obj)
        elif source_git:
            assert source_git == tree.get(path), f"Unpinned source to build: {source}"
        nodes[module] = node
        for dep in deps:
            visit(dep)
    roots = [args.only] if args.only else [CONSUMER, *([SIDES] if args.with_sides else [])]
    for target in roots:
        visit(target)
    suffix = f"-{roots[0]}" if args.only else ""
    write_json(BUILD / f"graph{suffix}.json", {"roots": roots, "reference": REFERENCE_PIN, "nodes": nodes})
    missing = {name for name, n in nodes.items() if "object" not in n}
    print(f"{len(nodes)} reachable source/object nodes, {len(missing)} builds needed", flush=True)
    print(Counter(n.split(".")[0] for n in missing), flush=True)
    if args.plan:
        return
    rank = {}
    def prioritize(n, score):
        if score <= rank.get(n, -1):
            return
        rank[n] = score
        for d in nodes[n]["imports"]:
            if d in missing:
                prioritize(d, score + 1)
    for n in missing:
        prioritize(n, 0)
    done = set(nodes) - missing
    failed = set()
    running = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        while missing or running:
            ready = sorted((n for n in missing if set(nodes[n]["imports"]) <= done),
                           key=lambda n: (-rank[n], n))
            for n in ready[:max(0, args.jobs - len(running))]:
                one = nodes[n]
                job = workers.submit(run, n, Path(one["source_root"]), Path(one["source"]))
                running[job] = n
                missing.remove(n)
            if not running:
                break
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in completed:
                n = running.pop(job)
                if job.result() == 0:
                    done.add(n)
                else:
                    failed.add(n)
            # Preserve diagnostics and stop submitting after the first exact
            # failure so the next build can test its bounded repair.
            if failed:
                break
    for job, n in running.items():
        (done if job.result() == 0 else failed).add(n)
    write_json(BUILD / f"status{suffix}.json", dict(done=sorted(done), failed=sorted(failed),
                                          pending=sorted(missing)))
    if failed or missing:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
