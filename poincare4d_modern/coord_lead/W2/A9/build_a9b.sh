#!/bin/zsh
set -eu
cd "${0:A:h}/../../.."

# Incremental read-only symlink overlay inside coord_lead/W2/A9/.direct
# (never modifies .lake/, Poincare4DModern/Accept/.direct/, or frozen vendor/layer_a2/).
python3 - <<'PY'
from pathlib import Path
dst = Path('coord_lead/W2/A9/.direct/Poincare4DModern').resolve()
dst.mkdir(parents=True, exist_ok=True)
# Refresh all symlinks while preserving our own compiled regular files
for q in list(dst.rglob('*')):
    if q.is_symlink():
        q.unlink()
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

LP="$PWD/coord_lead/W2/A9/.direct:$PWD/vendor/oai_smooth_sphere/.lake/build/lib/lean"
for d in "$PWD"/../stable435/formal/.lake/packages/*/.lake/build/lib/lean; do
  LP="$LP:$d"
done
LEAN="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin/lean"

f="$1"
out="coord_lead/W2/A9/.direct/${f%.lean}"
mkdir -p "${out:h}"
# If target is currently a symlink, remove it before writing real output
if [ -L "$out.olean" ]; then rm -f "$out.olean"; fi
if [ -L "$out.ilean" ]; then rm -f "$out.ilean"; fi
LEAN_PATH="$LP" "$LEAN" --root="$PWD" -o "$out.olean" -i "$out.ilean" "$f"
