#!/bin/bash
# Lead gate (read-only) for ONE file that is compiled outside the main library (frontier theorem, an acceptance file
# built into an overlay): recompile a scratch copy of the file and walk the closure of the named theorem
# (axioms reached, sorryAx, unknown constants, unsafe/partial). The theorem's type is printed for comparison.
# usage: gate_file.sh <file relative to poincare4d_modern> <full theorem name> <overlay dir relative to poincare4d_modern>
#   e.g. gate_file.sh Poincare4DModern/Final/Frontier_FR.lean \
#          Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR coord_lead/W2/FR/.direct
# Why a copy: a scratch lib directory placed first in LEAN_PATH would shadow the whole `Poincare4DModern` root, and
# the module walker of gate.sh does not root a theorem declared in the gate file itself.
R=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182
P=$R/poincare4d_modern
G=${GATE_SCRATCH:-/private/tmp/claude-502/-Users-zeng-Lean4D-worktrees-claude/8d7177f7-d0b0-45ee-ac5f-f61ce3a9d2e1/scratchpad/gates}
mkdir -p "$G"
LEAN=$R/toolchains/lean-4.35.0-darwin_aarch64/bin/lean
LP=$P/$3:$P/vendor/layer_a2/.lake/build/lib/lean:$P/vendor/oai_smooth_sphere/.lake/build/lib/lean
for p in Cli LeanSearchClient Qq aesop batteries importGraph mathlib plausible proofwidgets; do LP=$LP:$R/stable435/formal/.lake/packages/$p/.lake/build/lib/lean; done
F=$G/GateFile_$$.lean
cat "$P/$1" > "$F"
sed "s/__ROOTNAME__/$2/g" "$P/coord_lead/tools/walk_root.lean.part" >> "$F"
echo "== gate_file $1 $(date -u +%H:%M:%SZ) sha256=$(shasum -a 256 "$P/$1" | cut -d' ' -f1)"
cd "$G" && LEAN_PATH=$LP $LEAN "$F" 2>&1 | cut -c1-2500
echo "exit=${PIPESTATUS[0]} $(date -u +%H:%M:%SZ)"
