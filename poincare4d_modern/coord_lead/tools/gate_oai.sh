#!/bin/zsh
# Lead gate (read-only): load compiled modules as one environment, walk the closure of every project constant for
# sorryAx and non-standard axioms, and print the types of named theorems.
# variant for modules that import the vendored OAI library (objects direct-built into Poincare4DModern/Accept/.direct)
# usage: gate_oai.sh "<Module> [<Module> ...]" ["<theorem name> ..."]
R=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182
T=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/tools/modern_audit
G=/private/tmp/claude-502/-Users-zeng-Lean4D-worktrees-claude/8d7177f7-d0b0-45ee-ac5f-f61ce3a9d2e1/scratchpad/gates
mkdir -p $G; F=$G/Gate_$(date +%s)_$$.lean
for m in ${=1}; do echo "import $m"; done > $F
grep -v "^import" $T/AuditRoot.lean >> $F
for n in ${=2:-}; do echo "#check @$n"; done >> $F
LP=$R/poincare4d_modern/Poincare4DModern/Accept/.direct:$R/poincare4d_modern/vendor/oai_smooth_sphere/.lake/build/lib/lean
for p in LeanSearchClient Qq aesop batteries importGraph mathlib plausible proofwidgets; do LP=$LP:$R/stable435/formal/.lake/packages/$p/.lake/build/lib/lean; done
cd $G && LEAN_PATH=$LP $R/toolchains/lean-4.35.0-darwin_aarch64/bin/lean -DautoImplicit=false $F 2>&1 | cut -c1-700
