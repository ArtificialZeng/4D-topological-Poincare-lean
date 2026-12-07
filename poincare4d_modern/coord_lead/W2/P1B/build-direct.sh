#!/bin/zsh
set -eu
cd "${0:A:h}/../../.."
# Lean resolves a package prefix at the first matching root. Mirror the
# existing main library with read-only symlinks; direct-built objects coexist
# there without modifying the main library or lakefile.
python3 - <<'PYOVERLAY'
from pathlib import Path
src = Path('.lake/build/lib/lean/Poincare4DModern').resolve()
dst = Path('Poincare4DModern/Accept/.direct/Poincare4DModern').resolve()
for p in src.rglob('*'):
    q = dst / p.relative_to(src)
    if p.is_dir():
        q.mkdir(parents=True, exist_ok=True)
    elif not q.exists() and not q.is_symlink():
        q.symlink_to(p)
PYOVERLAY
export LEAN_PATH="$PWD/Poincare4DModern/Accept/.direct:$PWD/.lake/build/lib/lean:$PWD/vendor/oai_smooth_sphere/.lake/build/lib/lean"
for d in "$PWD"/../stable435/formal/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$d"
done
f="$1"
out="Poincare4DModern/Accept/.direct/${f%.lean}"
mkdir -p "${out:h}"
exec zsh "$PWD/../tmp/lean_slot_exec.sh" "$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin/lean" -o "$out.olean" -i "$out.ilean" "$f"
