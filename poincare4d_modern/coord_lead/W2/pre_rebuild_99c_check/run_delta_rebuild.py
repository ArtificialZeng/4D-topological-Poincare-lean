#!/usr/bin/env python3
"""Zero-overlay clean incremental from-source rebuild driver (CLAUDE-CMD-48 Front 2 Product 3).

Strict isolation guarantees:
1. NEVER writes to coord_lead/root_rebuild_out/, ROOT_BUILD_ORDER.txt, ROOT_CLOSURE_MANIFEST.txt,
   or any frozen .lean file.
2. Output directory: coord_lead/W2/pre_rebuild_99c_check/out/
   Log file:         coord_lead/W2/pre_rebuild_99c_check/rebuild_delta.log
3. LEAN_PATH contains STRICTLY:
     <out_dir>:<read_only_root_rebuild_out>:<../stable435/formal/.lake/packages/*/.lake/build/lib/lean>
   and explicitly asserts ZERO overlay paths (.lake/build inside poincare4d_modern, Accept/.direct,
   coord_lead/W2/A9/.direct, vendor/*/.lake).
4. Because Lean 4 resolves a top-level package root (e.g. Poincare4DModern/) to the FIRST dir
   in LEAN_PATH containing that directory, non-delta clean .olean files from read-only
   coord_lead/root_rebuild_out/ are linked via read-only symlinks into out_dir (and any target
   symlink is unlinked before lean writes, guaranteeing 0 bytes ever written to root_rebuild_out).
5. Uses exact per-package Lean compiler flags from coord_lead/tools/root_rebuild.sh.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

REPO = Path("/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern")
RRO = REPO / "coord_lead" / "root_rebuild_out"
BASE_DIR = REPO / "coord_lead" / "W2" / "pre_rebuild_99c_check"
OUT_DIR = BASE_DIR / "out"
LOG_PATH = BASE_DIR / "rebuild_delta.log"
LEAN_BIN = REPO.parent / "toolchains" / "lean-4.35.0-darwin_aarch64" / "bin" / "lean"
PKGS_DIR = REPO.parent / "stable435" / "formal" / ".lake" / "packages"

SRC_ROOTS = [
    REPO,
    REPO / "vendor" / "oai_smooth_sphere",
    REPO / "vendor" / "layer_a2",
    REPO / "vendor" / "layer_a2" / "src",
]

IMPORT_RE = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)")


def build_clean_lean_path() -> tuple[str, set[str]]:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    if not RRO.is_dir():
        raise SystemExit(f"ERROR: read-only root_rebuild_out missing: {RRO}")
    parts = [str(OUT_DIR.resolve()), str(RRO.resolve())]
    ext_mods: set[str] = set()
    for d in sorted(PKGS_DIR.glob("*/.lake/build/lib/lean")):
        if d.is_dir():
            parts.append(str(d.resolve()))
            for p in d.rglob("*.olean"):
                ext_mods.add(".".join(p.relative_to(d).with_suffix("").parts))
    lp = ":".join(parts)
    forbidden = [
        str((REPO / ".lake").resolve()),
        "Accept/.direct",
        "coord_lead/W2/A9/.direct",
        "vendor/",
    ]
    for bad in forbidden:
        assert bad not in lp, f"FORBIDDEN overlay path leaked into LEAN_PATH: {bad}"
    return lp, ext_mods


def find_src(mod: str) -> Path | None:
    parts = mod.split(".")
    for r in SRC_ROOTS:
        cand = r.joinpath(*parts).with_suffix(".lean")
        if cand.is_file():
            return cand
    return None


def parse_imports(p: Path) -> list[str]:
    res: list[str] = []
    in_block = False
    for line in p.read_text(encoding="utf-8", errors="replace").splitlines():
        s = line.strip()
        if in_block:
            if "-/" in s:
                in_block = False
            continue
        if s.startswith("/-"):
            if "-/" not in s:
                in_block = True
            continue
        if s.startswith("--"):
            continue
        m = IMPORT_RE.match(line)
        if m:
            res.append(m.group(1))
    return res


def lean_options_for(mod: str, rel_path: str) -> list[str]:
    if rel_path.startswith("vendor/oai_smooth_sphere/"):
        return ["-DautoImplicit=false"]
    if rel_path.startswith("vendor/layer_a2/"):
        if mod.startswith("DifferentialGeometry.") or mod == "DifferentialGeometry":
            return ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3"]
        if mod.startswith(("PoincareLib.", "Poincare4D.")) or mod in ("PoincareLib", "Poincare4D"):
            return ["-Dpp.unicode.fun=true", "-DautoImplicit=false"]
        return ["-Dpp.unicode.fun=true", "-DmaxHeartbeats=8000000"]
    return ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3"]


def load_rro_mods() -> dict[str, Path]:
    return {
        ".".join(p.relative_to(RRO).with_suffix("").parts): p
        for p in RRO.rglob("*.olean")
    }


ARTIFACT_EXTS = (".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".ir.sig")


def stage_rro_symlinks(rro_mods: dict[str, Path], delta_set: set[str]) -> int:
    """Create read-only symlinks in OUT_DIR for all non-delta clean artifacts from RRO."""
    linked = 0
    for mod, src_olean in rro_mods.items():
        if mod in delta_set:
            continue
        rel_stem = src_olean.relative_to(RRO).with_suffix("")
        src_stem = RRO / rel_stem
        dst_stem = OUT_DIR / rel_stem
        dst_stem.parent.mkdir(parents=True, exist_ok=True)
        for ext in ARTIFACT_EXTS:
            src_f = Path(str(src_stem) + ext)
            if src_f.is_file():
                dst_f = Path(str(dst_stem) + ext)
                if not dst_f.exists() and not dst_f.is_symlink():
                    dst_f.symlink_to(src_f.resolve())
                    linked += 1
    return linked


def compute_delta_from_seeds(seeds: list[str], ext_mods: set[str], rro_mods: dict[str, Path]):
    deps: dict[str, set[str]] = {}
    src_map: dict[str, Path] = {}
    missing: list[str] = []
    stack = list(seeds)
    seen = set()
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        if m in ext_mods or m in ("Init", "Lean", "Std", "Lake") or m.startswith(("Init.", "Lean.", "Std.", "Lake.")):
            continue
        sp = find_src(m)
        if sp is None:
            missing.append(m)
            continue
        src_map[m] = sp
        imps = parse_imports(sp)
        local_imps = set()
        for imp in imps:
            if imp in ext_mods or imp in ("Init", "Lean", "Std", "Lake") or imp.startswith(("Init.", "Lean.", "Std.", "Lake.")):
                continue
            local_imps.add(imp)
            if imp not in seen:
                stack.append(imp)
        deps[m] = local_imps
    if missing:
        raise SystemExit(f"ERROR: Missing source files for modules: {missing}")

    in_deg = {m: len(ds) for m, ds in deps.items()}
    rdeps: dict[str, list[str]] = {m: [] for m in deps}
    for m, ds in deps.items():
        for d in ds:
            if d in rdeps:
                rdeps[d].append(m)
    q = sorted([m for m, deg in in_deg.items() if deg == 0])
    topo = []
    while q:
        u = q.pop(0)
        topo.append(u)
        for v in rdeps[u]:
            in_deg[v] -= 1
            if in_deg[v] == 0:
                q.append(v)
    if len(topo) != len(deps):
        raise SystemExit(f"ERROR: Cycle detected in dependency graph: {len(topo)}/{len(deps)}")

    delta_set: set[str] = set()
    for m in topo:
        if m not in rro_mods or src_map[m].stat().st_mtime > rro_mods[m].stat().st_mtime or any(d in delta_set for d in deps[m]):
            delta_set.add(m)

    entries = []
    for idx, m in enumerate([x for x in topo if x in delta_set], start=1):
        rel = str(src_map[m].relative_to(REPO))
        entries.append((idx, m, rel, src_map[m]))
    in_delta_deps = {m: {d for d in deps[m] if d in delta_set} for _, m, _, _ in entries}
    return len(topo), len(topo) - len(entries), entries, in_delta_deps, delta_set


def load_delta_from_order_file(order_file: Path, rro_mods: dict[str, Path]):
    raw_lines = [
        ln.strip()
        for ln in order_file.read_text(encoding="utf-8").splitlines()
        if ln.strip() and not ln.strip().startswith("#")
    ]
    all_entries = []
    src_map: dict[str, Path] = {}
    for ln in raw_lines:
        parts = ln.split("\t")
        mod, rel = parts[0], parts[1]
        ap = REPO / rel
        if not ap.is_file():
            raise SystemExit(f"ERROR: Missing source in order file: {mod} -> {ap}")
        all_entries.append((mod, rel, ap))
        src_map[mod] = ap

    mod_set = set(src_map.keys())
    deps: dict[str, set[str]] = {}
    for mod, _, ap in all_entries:
        deps[mod] = {imp for imp in parse_imports(ap) if imp in mod_set}

    delta_set: set[str] = set()
    for mod, _, ap in all_entries:
        if mod not in rro_mods or ap.stat().st_mtime > rro_mods[mod].stat().st_mtime or any(d in delta_set for d in deps[mod]):
            delta_set.add(mod)

    entries = []
    for idx, (mod, rel, ap) in enumerate([e for e in all_entries if e[0] in delta_set], start=1):
        entries.append((idx, mod, rel, ap))
    in_delta_deps = {mod: {d for d in deps[mod] if d in delta_set} for _, mod, _, _ in entries}
    return len(all_entries), len(all_entries) - len(entries), entries, in_delta_deps, delta_set


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--phase", type=str, default="phase1")
    ap.add_argument("--order-file", type=str, default="")
    ap.add_argument("--seeds", type=str, default="")
    ap.add_argument("--priority-tiers", type=str, default="", help="Semicolon-separated comma-lists of seed modules to prioritize in order")
    ap.add_argument("--purge-stale", action="store_true", help="Before building, unlink all stale out/.olean (mtime < .lean) and their full transitive downstream dependents")
    ap.add_argument("--force-clean-substrings", type=str, default="", help="Comma-separated module name substrings whose out/ artifacts (and transitive downstream dependents) are unlinked before building")
    ap.add_argument("--reset-log", action="store_true")
    ap.add_argument("--stop-on-fail", action="store_true")
    args = ap.parse_args()

    lean_path, ext_mods = build_clean_lean_path()
    rro_mods = load_rro_mods()

    if args.order_file:
        total_n, rro_n, entries, in_deps, delta_set = load_delta_from_order_file(Path(args.order_file), rro_mods)
    else:
        seeds = [s.strip() for s in args.seeds.split(",") if s.strip()]
        if not seeds:
            raise SystemExit("ERROR: Provide --order-file or --seeds")
        total_n, rro_n, entries, in_deps, delta_set = compute_delta_from_seeds(seeds, ext_mods, rro_mods)

    linked_n = stage_rro_symlinks(rro_mods, delta_set)

    mod_to_entry = {ent[1]: ent for ent in entries}
    # Optional tier prioritization (still strictly topological via in_deps/rem)
    tier_rank: dict[str, int] = {}
    if args.priority_tiers:
        for t_idx, tier_str in enumerate(args.priority_tiers.split(";")):
            t_seeds = [s.strip() for s in tier_str.split(",") if s.strip()]
            if not t_seeds:
                continue
            _, _, t_entries, _, _ = compute_delta_from_seeds(t_seeds, ext_mods, rro_mods)
            for _, tm, _, _ in t_entries:
                if tm not in tier_rank:
                    tier_rank[tm] = t_idx
    order_pos = {ent[1]: (tier_rank.get(ent[1], 999), ent[0]) for ent in entries}
    rdeps: dict[str, list[str]] = {ent[1]: [] for ent in entries}
    for m, ds in in_deps.items():
        for d in ds:
            rdeps[d].append(m)

    # Optional pre-build stale + pattern transitive purge (ONLY real files in OUT_DIR, NEVER symlinks/RRO)
    purged_mods: list[str] = []
    if args.purge_stale or args.force_clean_substrings:
        force_pats = [s.strip() for s in args.force_clean_substrings.split(",") if s.strip()]
        seed_purge: set[str] = set()
        for _, m, _, abs_path in entries:
            ol = OUT_DIR.joinpath(*m.split(".")).with_suffix(".olean")
            if force_pats and any(pat in m for pat in force_pats):
                seed_purge.add(m)
            elif args.purge_stale and ol.is_file() and not ol.is_symlink():
                if ol.stat().st_mtime < abs_path.stat().st_mtime:
                    seed_purge.add(m)
        # Expand full transitive downstream closure via rdeps
        purge_set: set[str] = set(seed_purge)
        q_purge = list(seed_purge)
        while q_purge:
            u = q_purge.pop()
            for v in rdeps.get(u, []):
                if v not in purge_set:
                    purge_set.add(v)
                    q_purge.append(v)
        for m in sorted(purge_set):
            out_base = OUT_DIR.joinpath(*m.split("."))
            removed_any = False
            for ext in ARTIFACT_EXTS:
                p_ext = Path(str(out_base) + ext)
                if p_ext.is_file() and not p_ext.is_symlink():
                    p_ext.unlink()
                    removed_any = True
            if removed_any:
                purged_mods.append(m)

    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    jobs = max(1, args.jobs)

    def compile_one(ent):
        idx, mod, rel_path, abs_path = ent
        out_base = OUT_DIR.joinpath(*mod.split("."))
        out_base.parent.mkdir(parents=True, exist_ok=True)
        olean = out_base.with_suffix(".olean")
        ilean = out_base.with_suffix(".ilean")
        # Never write through a symlink to root_rebuild_out
        for ext in ARTIFACT_EXTS:
            p_ext = Path(str(out_base) + ext)
            if p_ext.is_symlink():
                p_ext.unlink()
        # Resume: if real olean already exists in OUT_DIR and is newer than source and all delta deps
        if olean.is_file() and not olean.is_symlink() and olean.stat().st_size > 0:
            omtime = olean.stat().st_mtime
            if omtime >= abs_path.stat().st_mtime:
                deps_ok = True
                for d in in_deps[mod]:
                    d_ol = OUT_DIR.joinpath(*d.split(".")).with_suffix(".olean")
                    if not d_ol.is_file() or d_ol.stat().st_mtime > omtime:
                        deps_ok = False
                        break
                if deps_ok:
                    return (idx, mod, rel_path, 0, 0.0, "CACHED_IN_OUT", "")
        cmd = [str(LEAN_BIN)] + lean_options_for(mod, rel_path) + [
            "-o", str(olean),
            "-i", str(ilean),
            str(abs_path),
        ]
        t0 = time.monotonic()
        proc = subprocess.run(cmd, cwd=str(REPO), env=env, capture_output=True, text=True)
        dt = time.monotonic() - t0
        out_txt = (proc.stdout or "") + (proc.stderr or "")
        if proc.returncode != 0 and olean.exists() and not olean.is_symlink():
            try:
                olean.unlink()
            except OSError:
                pass
        return (idx, mod, rel_path, proc.returncode, dt, "BUILT" if proc.returncode == 0 else "FAIL", out_txt)

    ready = sorted([m for m, ds in in_deps.items() if not ds], key=lambda x: order_pos[x])
    rem = {m: len(ds) for m, ds in in_deps.items()}
    t_all = time.monotonic()
    ok_count = 0
    cached_count = 0
    built_count = 0
    failures: list[tuple[int, str, str, int, float, str]] = []

    log_mode = "w" if args.reset_log else "a"
    with LOG_PATH.open(log_mode, encoding="utf-8") as logf:
        hdr = (
            f"# [{time.strftime('%Y-%m-%d %H:%M:%S')}] phase={args.phase} "
            f"total_closure={total_n} rro_prefix={rro_n} delta={len(entries)} "
            f"rro_symlinks_staged={linked_n} purged_prebuild={len(purged_mods)} jobs={jobs} out_dir={OUT_DIR}\n"
            f"# LEAN_PATH={lean_path}\n"
        )
        logf.write(hdr)
        logf.flush()
        print(hdr.strip(), flush=True)

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            running = {}
            stop_now = False
            while (ready or running) and not stop_now:
                while ready and len(running) < jobs:
                    m = ready.pop(0)
                    fut = pool.submit(compile_one, mod_to_entry[m])
                    running[fut] = m
                if not running:
                    break
                done, _ = wait(running.keys(), return_when=FIRST_COMPLETED)
                for fut in done:
                    m = running.pop(fut)
                    idx, mod, rel_path, rc, dt, status, out_txt = fut.result()
                    line_msg = f"D{idx}/{len(entries)}\t{mod}\trc={rc}\t{dt:.2f}s\t{status}\t{rel_path}"
                    logf.write(line_msg + "\n")
                    logf.flush()
                    if rc != 0:
                        failures.append((idx, mod, rel_path, rc, dt, out_txt))
                        err_hdr = f"FAIL D{idx}/{len(entries)} {mod} ({rel_path}) rc={rc} elapsed={dt:.2f}s"
                        logf.write(err_hdr + "\n" + out_txt + "\n")
                        logf.flush()
                        print(err_hdr, file=sys.stderr, flush=True)
                        print(out_txt[:2000], file=sys.stderr, flush=True)
                        if args.stop_on_fail:
                            stop_now = True
                            break
                        continue
                    ok_count += 1
                    if status == "CACHED_IN_OUT":
                        cached_count += 1
                    else:
                        built_count += 1
                    if ok_count <= 5 or ok_count % 20 == 0 or ok_count == len(entries):
                        print(f"[{ok_count}/{len(entries)} ok | built={built_count} cached={cached_count} fail={len(failures)}] {line_msg}", flush=True)
                    for nxt in rdeps[mod]:
                        rem[nxt] -= 1
                        if rem[nxt] == 0:
                            ready.append(nxt)
                    ready.sort(key=lambda x: order_pos[x])

        dt_all = time.monotonic() - t_all
        blocked = len(entries) - ok_count - len(failures)
        summary = (
            f"# [{time.strftime('%Y-%m-%d %H:%M:%S')}] SUMMARY phase={args.phase} "
            f"ok={ok_count}/{len(entries)} (built={built_count}, cached={cached_count}) "
            f"fail={len(failures)} blocked={blocked} elapsed={dt_all:.2f}s\n"
        )
        logf.write(summary)
        logf.flush()
        print(summary.strip(), flush=True)

    sys.exit(0 if not failures and ok_count == len(entries) else 1)


if __name__ == "__main__":
    main()
