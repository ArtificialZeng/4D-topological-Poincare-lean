#!/bin/zsh
set -eu
cd "${0:A:h}/../../.."

# Incremental read-only symlink overlay inside coord_lead/W2/A9/.direct (never modifies .lake/,
# Poincare4DModern/Accept/.direct/, or frozen vendor/layer_a2/; preserves compiled _A9_ .olean files).
python3 - <<'PY'
from pathlib import Path
dst = Path('coord_lead/W2/A9/.direct/Poincare4DModern').resolve()
dst.mkdir(parents=True, exist_ok=True)
# Refresh all symlinks while preserving our own compiled regular files.
for q in list(dst.rglob('*')):
    if q.is_symlink():
        q.unlink()
# Prefer P1B's direct-built OAI-dependent objects first, then main Lake objects.
for src_rel in [
    'Poincare4DModern/Accept/.direct/Poincare4DModern',
    '.lake/build/lib/lean/Poincare4DModern',
]:
    src = Path(src_rel).resolve()
    if not src.exists():
        continue
    for p in src.rglob('*'):
        q = dst / p.relative_to(src)
        if p.is_dir():
            q.mkdir(parents=True, exist_ok=True)
        elif not q.exists() and not q.is_symlink():
            q.symlink_to(p.resolve())
PY

LP="$PWD/coord_lead/W2/A9/.direct:$PWD/vendor/layer_a2/.lake/build/lib/lean:$PWD/vendor/oai_smooth_sphere/.lake/build/lib/lean"
for d in "$PWD"/../stable435/formal/.lake/packages/*/.lake/build/lib/lean; do
  LP="$LP:$d"
done
LEAN="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin/lean"

# Emit Poincare4DModern.Final.MasterReductionV2.olean into our overlay (source is frozen, read-only).
mkdir -p coord_lead/W2/A9/.direct/Poincare4DModern/Final
LEAN_PATH="$LP" "$LEAN" --root="$PWD" \
  -o coord_lead/W2/A9/.direct/Poincare4DModern/Final/MasterReductionV2.olean \
  -i coord_lead/W2/A9/.direct/Poincare4DModern/Final/MasterReductionV2.ilean \
  Poincare4DModern/Final/MasterReductionV2.lean > coord_lead/W2/A9/build_master_overlay.log 2>&1

# Compile Poincare4DModern/Final/Frontier_A9_V2.lean
LEAN_PATH="$LP" "$LEAN" --root="$PWD" \
  -o coord_lead/W2/A9/.direct/Poincare4DModern/Final/Frontier_A9_V2.olean \
  -i coord_lead/W2/A9/.direct/Poincare4DModern/Final/Frontier_A9_V2.ilean \
  Poincare4DModern/Final/Frontier_A9_V2.lean
