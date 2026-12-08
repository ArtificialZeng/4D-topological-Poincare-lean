#!/usr/bin/env bash
# ==============================================================================
# One-Click Clean-Room Build & Kernel Verifier for Freedman's 4D Topological
# Poincaré Conjecture in Lean 4.35.0
#
# Target theorem:
#   Poincare4DModern.Final.poincare_4d_topological
#   (poincare4d_modern/Poincare4DModern/Final/Poincare4DTopological.lean)
#
# Usage:
#   ./verify_poincare4d.sh                   # Full one-click verification from source
#   ./verify_poincare4d.sh --jobs 6          # Override parallel compiler workers
#   ./verify_poincare4d.sh --clean           # Wipe clean output directory before building
#   ./verify_poincare4d.sh --audit-only      # Fast (~5s) 4,608-file source & banned-token audit
#   ./verify_poincare4d.sh --gate-only       # Run kernel constant-DAG walk on existing clean build
# ==============================================================================
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MODERN_DIR="$SCRIPT_DIR/poincare4d_modern"
ORDER_FILE="$MODERN_DIR/coord_lead/W2/ROOT_BUILD_ORDER.txt"
MANIFEST_FILE="$MODERN_DIR/coord_lead/W2/ROOT_CLOSURE_MANIFEST.txt"
WALK_PART="$MODERN_DIR/coord_lead/tools/walk_root.lean.part"
BOOTSTRAP_DIR="$MODERN_DIR/coord_lead/mathlib_deps"
PKGS_DIR="$SCRIPT_DIR/stable435/formal/.lake/packages"
TOOLCHAIN="leanprover/lean4:v4.35.0"

OUT_DIR="$MODERN_DIR/.clean_verify_out"
EXTRA_RO_DIR=""
JOBS="${JOBS:-0}"
CLEAN_FIRST=0
AUDIT_ONLY=0
GATE_ONLY=0
AUTO_INSTALL_ELAN="${AUTO_INSTALL_ELAN:-1}"

usage() {
  cat <<'EOF'
Usage: ./verify_poincare4d.sh [OPTIONS]

Options:
  --jobs N              Parallel Lean compiler workers (default: auto-sized by CPU & RAM)
  --out-dir DIR         Clean output directory for compiled .olean/.ilean files
                        (default: poincare4d_modern/.clean_verify_out; resumable)
  --extra-clean-dir DIR Optional read-only pre-verified clean .olean directory
  --clean               Delete --out-dir before compiling from scratch
  --audit-only          Run 4,608-file source, topological DAG, SHA-256 & banned-token audit only
  --gate-only           Skip compilation and run kernel constant-DAG walk_root audit on --out-dir
  --no-install-elan     Do not auto-install elan if Lean 4.35.0 is not found
  -h, --help            Show this help message
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --jobs) JOBS="$2"; shift 2 ;;
    --out-dir) OUT_DIR="$2"; shift 2 ;;
    --extra-clean-dir) EXTRA_RO_DIR="$2"; shift 2 ;;
    --clean) CLEAN_FIRST=1; shift ;;
    --audit-only) AUDIT_ONLY=1; shift ;;
    --gate-only) GATE_ONLY=1; shift ;;
    --no-install-elan) AUTO_INSTALL_ELAN=0; shift ;;
    -h|--help) usage; exit 0 ;;
    *) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
done

if ! command -v python3 >/dev/null 2>&1; then
  echo "ERROR: python3 is required." >&2
  exit 2
fi

# Auto-detect safe worker count if --jobs was not specified (~4 GiB RAM per heavy 4D file)
if [[ "$JOBS" -le 0 ]]; then
  JOBS="$(python3 - <<'PY'
import os, subprocess, sys
cpus = os.cpu_count() or 2
ram_gb = 16
try:
    if sys.platform == "darwin":
        mem = int(subprocess.check_output(["sysctl", "-n", "hw.memsize"]).strip())
        ram_gb = max(4, mem // (1024 ** 3))
    elif os.path.exists("/proc/meminfo"):
        for ln in open("/proc/meminfo"):
            if ln.startswith("MemTotal:"):
                ram_gb = max(4, int(ln.split()[1]) // (1024 ** 2))
                break
except Exception:
    pass
safe = max(1, min(cpus, ram_gb // 4, 8))
print(safe)
PY
)"
fi

echo "=============================================================================="
echo " Freedman's 4D Topological Poincaré Conjecture — Clean-Room Lean 4.35.0 Verifier"
echo "=============================================================================="

# ------------------------------------------------------------------------------
# Step 1: Source Integrity, Exact Theorem Statement, & Banned-Token Audit
# ------------------------------------------------------------------------------
echo "[Step 1/4] Auditing 4,608-module transitive source closure & root theorem signature..."
python3 - "$MODERN_DIR" "$ORDER_FILE" "$MANIFEST_FILE" <<'PY'
import hashlib, os, re, sys

modern = sys.argv[1]
order_file = sys.argv[2]
manifest_file = sys.argv[3]

expected_stmt = """theorem poincare_4d_topological
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :="""

root_path = os.path.join(modern, "Poincare4DModern/Final/Poincare4DTopological.lean")
if not os.path.isfile(root_path):
    sys.exit(f"FAIL: Missing root file {root_path}")
root_src = open(root_path, encoding="utf-8").read()
if expected_stmt not in root_src:
    sys.exit("FAIL: Root theorem signature in Poincare4DTopological.lean does not match frozen specification!")
if "PENDING_SLOT" in root_src:
    sys.exit("FAIL: Placeholder token PENDING_SLOT found in Poincare4DTopological.lean!")

order_lines = [
    ln.strip() for ln in open(order_file, encoding="utf-8").read().splitlines()
    if ln.strip() and not ln.strip().startswith("#")
]
if not order_lines:
    sys.exit("FAIL: Empty ROOT_BUILD_ORDER.txt")
if order_lines[-1].split("\t")[0] != "Poincare4DModern.Final.Poincare4DTopological":
    sys.exit("FAIL: Final entry in ROOT_BUILD_ORDER.txt is not Poincare4DModern.Final.Poincare4DTopological")

manifest_shas = {}
if os.path.isfile(manifest_file):
    for ln in open(manifest_file, encoding="utf-8").read().splitlines():
        s = ln.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split("\t")
        if len(parts) >= 3:
            # Support either (mod, rel, sha, ...) or (sha, mod, rel) formats
            for p in parts:
                if re.fullmatch(r"[0-9a-f]{64}", p):
                    manifest_shas[parts[0] if parts[0] != p else parts[1]] = p
                    break

imp_re = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)")
ban_re = re.compile(r"\b(sorry|admit|axiom|unsafe|partial|opaque|implemented_by|extern)\b")

def strip_comments_and_strings(txt: str) -> str:
    i, n = 0, len(txt)
    out = []
    depth = 0
    in_str = False
    while i < n:
        if not in_str and txt[i:i+2] == "/-":
            depth += 1; i += 2; continue
        if depth > 0:
            if txt[i:i+2] == "-/":
                depth -= 1; i += 2; continue
            i += 1; continue
        if not in_str and txt[i:i+2] == "--":
            while i < n and txt[i] != "\n":
                i += 1
            continue
        if txt[i] == '"':
            bs = 0
            k = i - 1
            while k >= 0 and txt[k] == "\\":
                bs += 1; k -= 1
            if bs % 2 == 0:
                in_str = not in_str
            i += 1; continue
        if not in_str:
            out.append(txt[i])
        i += 1
    return "\n".join(
        ln for ln in "".join(out).splitlines()
        if not ln.strip().startswith("#print axioms")
    )

pos = {}
entries = []
for idx, ln in enumerate(order_lines):
    parts = ln.split("\t")
    if len(parts) < 2:
        sys.exit(f"FAIL: Malformed line {idx+1} in ROOT_BUILD_ORDER.txt")
    mod, rel = parts[0], parts[1]
    if mod in pos:
        sys.exit(f"FAIL: Duplicate module {mod} in ROOT_BUILD_ORDER.txt")
    fp = os.path.join(modern, rel)
    if not os.path.isfile(fp):
        sys.exit(f"FAIL: Missing source file {rel} for module {mod}")
    pos[mod] = idx
    entries.append((idx, mod, rel, fp))

total_lines = 0
sha_mismatch = 0
for idx, mod, rel, fp in entries:
    raw = open(fp, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    if mod in manifest_shas and manifest_shas[mod] != sha:
        sha_mismatch += 1
    txt = raw.decode("utf-8", errors="replace")
    total_lines += txt.count("\n") + (0 if txt.endswith("\n") or not txt else 1)
    cleaned = strip_comments_and_strings(txt)
    bh = ban_re.findall(cleaned)
    if bh:
        sys.exit(f"FAIL: Banned token(s) {bh} found in {rel}")
    for ln in cleaned.splitlines():
        im = imp_re.match(ln)
        if im:
            dep = im.group(1)
            if dep in pos:
                if pos[dep] >= idx:
                    sys.exit(f"FAIL: Topological order violation: {mod} imports later module {dep}")
            elif dep.startswith(("Poincare4DModern.", "OAI.")):
                sys.exit(f"FAIL: Unlisted local dependency {dep} imported by {mod}")

if sha_mismatch > 0:
    sys.exit(f"FAIL: {sha_mismatch} file(s) differed from ROOT_CLOSURE_MANIFEST.txt SHA-256")

root_sha = hashlib.sha256(root_src.encode("utf-8")).hexdigest()
print(f"  [OK] Root signature exact (SHA-256: {root_sha[:16]}...)")
print(f"  [OK] {len(entries):,} transitive source modules ({total_lines:,} lines of Lean)")
print(f"  [OK] 0 missing sources, 0 cycles, 0 banned tokens (sorry/admit/axiom/unsafe/partial/opaque)")
PY

if [[ "$AUDIT_ONLY" -eq 1 ]]; then
  echo "[PASS] Source audit completed successfully (--audit-only)."
  exit 0
fi

# ------------------------------------------------------------------------------
# Step 2: Resolve Lean 4.35.0 Toolchain & Bootstrap Pinned Mathlib4 Cache
# ------------------------------------------------------------------------------
echo "[Step 2/4] Resolving Lean 4.35.0 toolchain & pinned Mathlib4 packages..."
export PATH="$HOME/.elan/bin:$PATH"

LEAN_BIN=""
LAKE_BIN=""

# 1. Check bundled local toolchain directory if present
for tc_dir in "$SCRIPT_DIR"/toolchains/lean-4.35.0-*; do
  if [[ -x "$tc_dir/bin/lean" && -x "$tc_dir/bin/lake" ]]; then
    LEAN_BIN="$tc_dir/bin/lean"
    LAKE_BIN="$tc_dir/bin/lake"
    break
  fi
done

# 2. Otherwise use elan
if [[ -z "$LEAN_BIN" ]]; then
  if ! command -v elan >/dev/null 2>&1; then
    if [[ "$AUTO_INSTALL_ELAN" -eq 1 ]]; then
      echo "  elan not found; installing elan + $TOOLCHAIN..."
      curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain "$TOOLCHAIN"
      export PATH="$HOME/.elan/bin:$PATH"
    else
      echo "ERROR: Lean 4.35.0 / elan not found. Install elan: https://elan.lean-lang.org" >&2
      exit 2
    fi
  fi
  elan toolchain install "$TOOLCHAIN" >/dev/null
  TC_SYSROOT="$(elan which --toolchain "$TOOLCHAIN" lean)"
  LEAN_BIN="$TC_SYSROOT"
  LAKE_BIN="$(elan which --toolchain "$TOOLCHAIN" lake)"
fi

echo "  [OK] Lean binary: $("$LEAN_BIN" --version | head -n 1)"

if [[ ! -d "$PKGS_DIR/mathlib/.lake/build/lib/lean/Mathlib" ]]; then
  echo "  Bootstrapping pinned Mathlib4 (v4.35.0, rev 56a005855ea1) & downloading prebuilt .olean cache..."
  mkdir -p "$(dirname "$PKGS_DIR")"
  (
    cd "$BOOTSTRAP_DIR"
    "$LAKE_BIN" update mathlib -R >/dev/null 2>&1 || true
    "$LAKE_BIN" exe cache get
  )
fi

if [[ ! -d "$PKGS_DIR/mathlib/.lake/build/lib/lean/Mathlib" ]]; then
  echo "ERROR: Mathlib4 .olean cache not found under $PKGS_DIR/mathlib/.lake/build/lib/lean" >&2
  exit 2
fi
echo "  [OK] Pinned Mathlib4 .olean cache ready."

# Construct strictly clean, zero-overlay LEAN_PATH
mkdir -p "$OUT_DIR"
OUT_DIR_ABS="$(cd "$OUT_DIR" && pwd)"
CLEAN_LEAN_PATH="$OUT_DIR_ABS"
if [[ -n "$EXTRA_RO_DIR" ]]; then
  EXTRA_RO_ABS="$(cd "$EXTRA_RO_DIR" && pwd)"
  CLEAN_LEAN_PATH="$CLEAN_LEAN_PATH:$EXTRA_RO_ABS"
fi
for pkg_lib in "$PKGS_DIR"/*/.lake/build/lib/lean; do
  if [[ -d "$pkg_lib" ]]; then
    CLEAN_LEAN_PATH="$CLEAN_LEAN_PATH:$pkg_lib"
  fi
done

# ------------------------------------------------------------------------------
# Step 3: Clean-Room Topological Compilation From .lean Source (Zero Overlay)
# ------------------------------------------------------------------------------
if [[ "$GATE_ONLY" -eq 0 ]]; then
  if [[ "$CLEAN_FIRST" -eq 1 ]]; then
    echo "  Cleaning $OUT_DIR_ABS (--clean)..."
    rm -rf "$OUT_DIR_ABS"
    mkdir -p "$OUT_DIR_ABS"
  fi
  echo "[Step 3/4] Compiling all 4,608 modules from .lean source (jobs=$JOBS, out=$OUT_DIR_ABS)..."
  python3 - "$MODERN_DIR" "$ORDER_FILE" "$LEAN_BIN" "$OUT_DIR_ABS" "$CLEAN_LEAN_PATH" "$JOBS" "$EXTRA_RO_DIR" <<'PY'
import os, re, subprocess, sys, time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

repo = Path(sys.argv[1])
order_file = Path(sys.argv[2])
lean_bin = sys.argv[3]
out_dir = Path(sys.argv[4])
lean_path = sys.argv[5]
jobs = max(1, int(sys.argv[6]))
extra_ro = Path(sys.argv[7]).resolve() if sys.argv[7] else None

raw_lines = [ln.strip() for ln in order_file.read_text(encoding="utf-8").splitlines() if ln.strip() and not ln.strip().startswith("#")]
entries = []
mod_to_entry = {}
for idx, ln in enumerate(raw_lines, 1):
    mod, rel_path = ln.split("\t")[:2]
    abs_path = repo / rel_path
    ent = (idx, mod, rel_path, abs_path)
    entries.append(ent)
    mod_to_entry[mod] = ent

import_re = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)")
def parse_deps(p: Path):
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
    ds = parse_deps(abs_path)
    in_deps[mod] = set(ds)
    for d in ds:
        rdeps[d].append(mod)

def lean_options_for(mod: str, rel_path: str):
    if rel_path.startswith("vendor/oai_smooth_sphere/"):
        return ["-DautoImplicit=false"]
    if rel_path.startswith("vendor/layer_a2/"):
        if mod.startswith("DifferentialGeometry.") or mod == "DifferentialGeometry":
            return ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3"]
        if mod.startswith(("PoincareLib.", "Poincare4D.")) or mod in ("PoincareLib", "Poincare4D"):
            return ["-Dpp.unicode.fun=true", "-DautoImplicit=false"]
        return ["-Dpp.unicode.fun=true", "-DmaxHeartbeats=8000000"]
    return ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3"]

env = os.environ.copy()
env["LEAN_PATH"] = lean_path
log_path = out_dir / "rebuild.log"

def find_existing_olean(m: str):
    rel_ol = Path(*m.split(".")).with_suffix(".olean")
    p1 = out_dir / rel_ol
    if p1.is_file() and not p1.is_symlink() and p1.stat().st_size > 0:
        return ("out", p1)
    if extra_ro is not None:
        p2 = extra_ro / rel_ol
        if p2.is_file() and p2.stat().st_size > 0:
            return ("ro", p2)
    return (None, None)

def compile_one(ent):
    idx, mod, rel_path, abs_path = ent
    rel_ol = Path(*mod.split(".")).with_suffix(".olean")
    olean = out_dir / rel_ol
    ilean = olean.with_suffix(".ilean")
    min_mtime = abs_path.stat().st_mtime
    for dep in in_deps[mod]:
        _, dep_ol = find_existing_olean(dep)
        if dep_ol is not None:
            min_mtime = max(min_mtime, dep_ol.stat().st_mtime)
    tag, cur_ol = find_existing_olean(mod)
    if cur_ol is not None and cur_ol.stat().st_mtime >= min_mtime:
        return (idx, mod, rel_path, 0, 0.0, "CACHED" if tag == "out" else "CACHED_RO", "")
    if olean.is_symlink():
        olean.unlink()
    olean.parent.mkdir(parents=True, exist_ok=True)
    cmd = [lean_bin] + lean_options_for(mod, rel_path) + ["-o", str(olean), "-i", str(ilean), str(abs_path)]
    t0 = time.monotonic()
    proc = subprocess.run(cmd, cwd=str(repo), env=env, capture_output=True, text=True)
    dt = time.monotonic() - t0
    return (idx, mod, rel_path, proc.returncode, dt, "BUILT", (proc.stdout or "") + (proc.stderr or ""))

order_pos = {mod: idx for idx, mod, _, _ in entries}
ready = sorted([mod for mod, ds in in_deps.items() if not ds], key=lambda m: order_pos[m])
rem = {m: len(ds) for m, ds in in_deps.items()}

t_all = time.monotonic()
completed = 0
built_cnt = 0
failed = None

with log_path.open("a", encoding="utf-8") as logf:
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while (ready or running) and failed is None:
            while ready and len(running) < jobs:
                m = ready.pop(0)
                running[pool.submit(compile_one, mod_to_entry[m])] = m
            if not running:
                break
            done, _ = wait(running.keys(), return_when=FIRST_COMPLETED)
            for fut in done:
                m = running.pop(fut)
                idx, mod, rel_path, rc, dt, status, out_txt = fut.result()
                logf.write(f"L{idx}\t{mod}\trc={rc}\t{dt:.2f}s\t{status}\t{rel_path}\n")
                logf.flush()
                if rc != 0:
                    failed = (idx, mod, rel_path, rc, out_txt)
                    print(f"FAIL L{idx} {mod} ({rel_path}) rc={rc}\n{out_txt}", file=sys.stderr, flush=True)
                    break
                completed += 1
                if status == "BUILT":
                    built_cnt += 1
                if completed % 50 == 0 or completed == len(entries):
                    elapsed = time.monotonic() - t_all
                    print(f"  [{completed}/{len(entries)}] built={built_cnt} elapsed={elapsed:.1f}s last={mod}", flush=True)
                for nxt in rdeps[mod]:
                    rem[nxt] -= 1
                    if rem[nxt] == 0:
                        ready.append(nxt)
                ready.sort(key=lambda x: order_pos[x])

if failed is not None:
    sys.exit(1)
if completed != len(entries):
    sys.exit(f"FAIL: Deadlock: completed {completed}/{len(entries)}")
print(f"  [OK] All {completed:,} modules verified/compiled (newly built: {built_cnt:,}) in {time.monotonic()-t_all:.1f}s.")
PY
else
  echo "[Step 3/4] Skipping compilation (--gate-only); verifying against $CLEAN_LEAN_PATH"
fi

# ------------------------------------------------------------------------------
# Step 4: Kernel Constant-DAG Closure Walk & Axiom Gate on Root Theorem
# ------------------------------------------------------------------------------
echo "[Step 4/4] Running Lean 4.35.0 kernel constant-DAG walk & axiom audit on Poincare4DModern.Final.poincare_4d_topological..."
GATE_TMP="$(mktemp -d "${TMPDIR:-/tmp}/poincare4d_root_gate.XXXXXX")"
trap 'rm -rf "$GATE_TMP"' EXIT

python3 - "$WALK_PART" "$GATE_TMP/RootGate.lean" <<'PY'
import sys
walk = open(sys.argv[1], encoding="utf-8").read().replace("__ROOTNAME__", "Poincare4DModern.Final.poincare_4d_topological")
with open(sys.argv[2], "w", encoding="utf-8") as f:
    f.write("import Poincare4DModern.Final.Poincare4DTopological\n\n")
    f.write("#check @Poincare4DModern.Final.poincare_4d_topological\n")
    f.write("#print axioms Poincare4DModern.Final.poincare_4d_topological\n\n")
    f.write(walk + "\n")
PY

LEAN_PATH="$CLEAN_LEAN_PATH" "$LEAN_BIN" "$GATE_TMP/RootGate.lean" | tee "$GATE_TMP/gate_out.txt"

python3 - "$GATE_TMP/gate_out.txt" <<'PY'
import re, sys
out = open(sys.argv[1], encoding="utf-8").read()
if "WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []" not in out:
    sys.exit("FAIL: Kernel walk detected sorryAx, unknown constants, or unsafe/partial definitions!")
m = re.search(r"WALK axioms=\[([^\]]*)\]", out)
if not m:
    sys.exit("FAIL: Missing WALK axioms line in kernel output!")
axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
allowed = {"propext", "Classical.choice", "Quot.sound"}
if not axs.issubset(allowed):
    sys.exit(f"FAIL: Non-standard axioms detected: {axs - allowed}")
vm = re.search(r"visited=(\d+)", out)
visited = int(vm.group(1)) if vm else 0
print("==============================================================================")
print(f" [PASS] FREEDMAN'S 4D TOPOLOGICAL POINCARÉ CONJECTURE VERIFIED (EXIT 0)")
print(f"        Theorem : Poincare4DModern.Final.poincare_4d_topological")
print(f"        Closure : 4,608 Lean modules | {visited:,} kernel constants traversed")
print(f"        Axioms  : {sorted(axs)} (standard 3 axioms only)")
print(f"        Safety  : sorryAx=false, unknown=0, unsafe_or_partial=0")
print("==============================================================================")
PY
