#!/bin/zsh
# Lead gate, step 2: closure walk of one theorem. Run gate_build_ov.py first.
# Usage: GATE_HOME=<scratch dir> zsh gate_run.sh <tag> <source file stem in Poincare4DModern/Core> <fully qualified theorem name>
# Result in $GATE_HOME/<tag>/out.txt. PASS = EXIT 0, WALK axioms within propext/Classical.choice/Quot.sound,
# sorryAx_reached=false unknown=0 unsafe_or_partial=0. Takes 16-60 s.
[ -n "$GATE_HOME" ] || { echo "set GATE_HOME to a scratch directory"; exit 2; }
R=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182
P=$R/poincare4d_modern
tag=$1; stem=$2; root=$3
mkdir -p "$GATE_HOME/$tag"
cp "$P/Poincare4DModern/Core/$stem.lean" "$GATE_HOME/$tag/Gate.lean"
shasum -a 256 "$P/Poincare4DModern/Core/$stem.lean" | cut -c1-16 > "$GATE_HOME/$tag/sha.txt"
python3 - "$P/coord_lead/tools/walk_root.lean.part" "$root" >> "$GATE_HOME/$tag/Gate.lean" <<'PY'
import sys
print(); print(open(sys.argv[1],encoding='utf-8').read().replace('__ROOTNAME__',sys.argv[2]))
PY
LP="$GATE_HOME/ov:$P/vendor/layer_a2/.lake/build/lib/lean:$P/vendor/oai_smooth_sphere/.lake/build/lib/lean"
for p in Cli LeanSearchClient Qq aesop batteries importGraph mathlib plausible proofwidgets; do LP="$LP:$R/stable435/formal/.lake/packages/$p/.lake/build/lib/lean"; done
start=$(date +%s)
LEAN_PATH="$LP" "$R/toolchains/lean-4.35.0-darwin_aarch64/bin/lean" "$GATE_HOME/$tag/Gate.lean" > "$GATE_HOME/$tag/out.txt" 2>&1
echo "EXIT $? secs $(( $(date +%s) - start ))" >> "$GATE_HOME/$tag/out.txt"
