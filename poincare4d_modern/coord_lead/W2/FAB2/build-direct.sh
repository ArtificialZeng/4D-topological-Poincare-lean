#!/bin/zsh
set -eu
cd "${0:A:h}/../../.."
# FAB2's own build recipe: like coord_lead/W2/P1B/build-direct.sh, but it also
# picks up the compiled objects of the sibling lane overlays that FAB2 is
# allowed to import (A9's `.direct` overlay holds `OAI_A9_*`).
#
# The main library is mirrored into `Poincare4DModern/Accept/.direct` with
# read-only symlinks; anything a sibling lane compiled but the main library
# lacks is symlinked in as well, so that Lean's module resolution finds it.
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
# sibling lane overlays
for ov in sorted(Path('coord_lead/W2').glob('*/.direct/Poincare4DModern')):
    if not ov.is_dir():
        continue
    for p in ov.rglob('*.olean'):
        q = dst / p.relative_to(ov)
        q.parent.mkdir(parents=True, exist_ok=True)
        if not q.exists() and not q.is_symlink():
            q.symlink_to(p.resolve())
    for p in ov.rglob('*.ilean'):
        q = dst / p.relative_to(ov)
        q.parent.mkdir(parents=True, exist_ok=True)
        if not q.exists() and not q.is_symlink():
            q.symlink_to(p.resolve())
PYOVERLAY
export LEAN_PATH="$PWD/Poincare4DModern/Accept/.direct:$PWD/.lake/build/lib/lean:$PWD/vendor/oai_smooth_sphere/.lake/build/lib/lean"
for d in "$PWD"/../stable435/formal/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$d"
done
f="$1"
out="Poincare4DModern/Accept/.direct/${f%.lean}"
mkdir -p "${out:h}"
"$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin/lean" -o "$out.olean" -i "$out.ilean" "$f"
