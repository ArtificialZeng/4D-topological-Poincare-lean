#!/usr/bin/env zsh
# Clean-from-source topological rebuild script (CLAUDE_LEAD_MSG_25.md §4.2).
# Usage:
#   coord_lead/tools/root_rebuild.sh <output_dir> <jobs> [start_line] [end_line]
#
# Guarantees:
# 1. Reads ONLY source files listed in coord_lead/W2/ROOT_BUILD_ORDER.txt (1-based [start_line..end_line]).
# 2. Writes ONLY into <output_dir> (creates <output_dir>/.olean, .ilean, and <output_dir>/rebuild.log).
# 3. LEAN_PATH contains STRICTLY <output_dir> + external Mathlib/dependency packages
#    (../stable435/formal/.lake/packages/*/.lake/build/lib/lean).
#    NEVER references poincare4d_modern/.lake/build/lib/lean, Accept/.direct, or vendor/*/.lake!
# 4. Applies exact per-package Lean compiler options from poincare4d_modern/lakefile.toml,
#    vendor/oai_smooth_sphere/lakefile.toml, and vendor/layer_a2/lakefile.toml.
# 5. Schedules modules in strict dependency-respecting topological order up to <jobs> workers,
#    logs exit code and elapsed seconds per module, and stops immediately on first failure
#    reporting the failing module name and compiler output.
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 4 ]; then
  echo "Usage: $0 <output_dir> <jobs> [start_line] [end_line]" >&2
  exit 2
fi

OUT_DIR="$1"
JOBS="$2"
START_LINE="${3:-1}"
END_LINE="${4:-0}"

SCRIPT_DIR="${0:A:h}"
REPO_ROOT="${SCRIPT_DIR:h:h}"
ORDER_FILE="$REPO_ROOT/coord_lead/W2/ROOT_BUILD_ORDER.txt"
LEAN_BIN="${REPO_ROOT:h}/toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
PKGS_DIR="${REPO_ROOT:h}/stable435/formal/.lake/packages"

if [ ! -f "$ORDER_FILE" ]; then
  echo "ERROR: Build order file not found: $ORDER_FILE" >&2
  exit 2
fi
if [ ! -x "$LEAN_BIN" ]; then
  echo "ERROR: Lean binary not found/executable: $LEAN_BIN" >&2
  exit 2
fi

mkdir -p "$OUT_DIR"
OUT_DIR_ABS="$(cd "$OUT_DIR" && pwd)"

# Construct strictly clean LEAN_PATH: ONLY <output_dir> + external Mathlib/package libraries.
CLEAN_LEAN_PATH="$OUT_DIR_ABS"
for d in "$PKGS_DIR"/*/.lake/build/lib/lean; do
  if [ -d "$d" ]; then
    CLEAN_LEAN_PATH="$CLEAN_LEAN_PATH:$d"
  fi
done

exec python3 - "$REPO_ROOT" "$ORDER_FILE" "$LEAN_BIN" "$OUT_DIR_ABS" "$CLEAN_LEAN_PATH" "$JOBS" "$START_LINE" "$END_LINE" <<'PY'
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from pathlib import Path

repo = Path(sys.argv[1])
order_file = Path(sys.argv[2])
lean_bin = sys.argv[3]
out_dir = Path(sys.argv[4])
lean_path = sys.argv[5]
jobs = max(1, int(sys.argv[6]))
start_line = max(1, int(sys.argv[7]))
end_line_arg = int(sys.argv[8])

raw_lines = [ln.strip() for ln in order_file.read_text(encoding="utf-8").splitlines() if ln.strip() and not ln.strip().startswith("#")]
total_lines = len(raw_lines)
end_line = total_lines if end_line_arg <= 0 else min(total_lines, end_line_arg)
if start_line > end_line:
    print(f"ERROR: start_line ({start_line}) > end_line ({end_line})", file=sys.stderr)
    sys.exit(2)

entries = []  # (line_no, mod, rel_path, abs_path)
mod_to_entry = {}
for idx in range(start_line, end_line + 1):
    parts = raw_lines[idx - 1].split("\t")
    if len(parts) < 2:
        print(f"ERROR: Malformed line {idx} in {order_file}: {raw_lines[idx - 1]}", file=sys.stderr)
        sys.exit(2)
    mod, rel_path = parts[0], parts[1]
    abs_path = repo / rel_path
    if not abs_path.is_file():
        print(f"ERROR: Missing source file for line {idx} {mod}: {abs_path}", file=sys.stderr)
        sys.exit(2)
    ent = (idx, mod, rel_path, abs_path)
    entries.append(ent)
    mod_to_entry[mod] = ent

# Parse in-range dependencies so parallel workers NEVER race a dependency even at jobs > 1.
import_re = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)")
def parse_in_range_deps(p: Path):
    dset, in_block = set(), False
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
        m = import_re.match(line)
        if m and m.group(1) in mod_to_entry:
            dset.add(m.group(1))
    return dset

in_deps = {}
rdeps = {m: [] for _, m, _, _ in entries}
for idx, mod, rel_path, abs_path in entries:
    dset = parse_in_range_deps(abs_path)
    in_deps[mod] = set(dset)
    for d in dset:
        rdeps[d].append(mod)

# Exact per-package Lean compiler options (from lakefile.toml files)
def lean_options_for(mod: str, rel_path: str):
    if rel_path.startswith("vendor/oai_smooth_sphere/"):
        return ["-DautoImplicit=false"]
    if rel_path.startswith("vendor/layer_a2/"):
        if mod.startswith("DifferentialGeometry.") or mod == "DifferentialGeometry":
            return ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3"]
        if mod.startswith("PoincareLib.") or mod == "PoincareLib" or mod.startswith("Poincare4D.") or mod == "Poincare4D":
            return ["-Dpp.unicode.fun=true", "-DautoImplicit=false"]
        # LayerA top-level modules
        return ["-Dpp.unicode.fun=true", "-DmaxHeartbeats=8000000"]
    # Poincare4DModern.*
    return ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3"]

env = os.environ.copy()
env["LEAN_PATH"] = lean_path
log_path = out_dir / "rebuild.log"

def compile_one(ent):
    idx, mod, rel_path, abs_path = ent
    out_base = out_dir.joinpath(*mod.split("."))
    out_base.parent.mkdir(parents=True, exist_ok=True)
    olean = out_base.with_suffix(".olean")
    ilean = out_base.with_suffix(".ilean")
    # Support resuming clean ranges if olean already exists in the brand-new output_dir
    if olean.is_file() and olean.stat().st_size > 0:
        return (idx, mod, rel_path, 0, 0.0, "CACHED_IN_OUTDIR", "")
    cmd = [lean_bin] + lean_options_for(mod, rel_path) + [
        "-o", str(olean),
        "-i", str(ilean),
        str(abs_path),
    ]
    t0 = time.monotonic()
    proc = subprocess.run(cmd, cwd=str(repo), env=env, capture_output=True, text=True)
    dt = time.monotonic() - t0
    out_txt = (proc.stdout or "") + (proc.stderr or "")
    return (idx, mod, rel_path, proc.returncode, dt, "BUILT", out_txt)

# Order ready queue by original topological line number
order_pos = {mod: idx for idx, mod, _, _ in entries}
ready = sorted([mod for mod, ds in in_deps.items() if not ds], key=lambda m: order_pos[m])
remaining_deps = {m: len(ds) for m, ds in in_deps.items()}

t_all = time.monotonic()
completed = 0
failed = None

with log_path.open("a", encoding="utf-8") as logf:
    header = (
        f"# root_rebuild.sh start lines={start_line}..{end_line} ({len(entries)} modules) "
        f"jobs={jobs} out_dir={out_dir}\n"
        f"# LEAN_PATH={lean_path}\n"
    )
    logf.write(header)
    logf.flush()
    print(header.strip(), flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while (ready or running) and failed is None:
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
                line_msg = f"L{idx}\t{mod}\trc={rc}\t{dt:.2f}s\t{status}\t{rel_path}"
                logf.write(line_msg + "\n")
                logf.flush()
                if rc != 0:
                    failed = (idx, mod, rel_path, rc, dt, out_txt)
                    err_hdr = f"FAIL L{idx} {mod} ({rel_path}) rc={rc} elapsed={dt:.2f}s"
                    logf.write(err_hdr + "\n" + out_txt + "\n")
                    logf.flush()
                    print(err_hdr, file=sys.stderr, flush=True)
                    print(out_txt, file=sys.stderr, flush=True)
                    break
                completed += 1
                if completed % 25 == 0 or completed == len(entries) or len(entries) <= 20:
                    print(f"[{completed}/{len(entries)}] {line_msg}", flush=True)
                for nxt in rdeps[mod]:
                    remaining_deps[nxt] -= 1
                    if remaining_deps[nxt] == 0:
                        ready.append(nxt)
                ready.sort(key=lambda x: order_pos[x])

        if failed is not None:
            for fut in list(running.keys()):
                fut.cancel()

if failed is not None:
    sys.exit(failed[3] if failed[3] != 0 else 1)

if completed != len(entries):
    print(f"ERROR: Deadlock or unresolved internal cycle: completed {completed}/{len(entries)}", file=sys.stderr)
    sys.exit(1)

dt_all = time.monotonic() - t_all
summary = f"PASS lines={start_line}..{end_line} ({completed}/{len(entries)} modules) total_elapsed={dt_all:.2f}s out_dir={out_dir}"
with log_path.open("a", encoding="utf-8") as logf:
    logf.write(summary + "\n")
print(summary, flush=True)
PY
