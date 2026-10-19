#!/bin/bash
# Single-file compile for WhiteheadLimitQuotient.lean: the read-only CL-PROTOTYPE-LIMIT-QUOTIENT contract objects first,
# then Claude's dev-objects, the read-only CL-WHITEHEAD-CANTOR-EXIT packet LEAN_PATH and the read-only DS063 objects.
# Output olean into Claude's dev-objects. Official toolchain, same flags as the other build scripts.
OLD=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182
LEAN=$OLD/toolchains/lean-4.35.0-darwin_aarch64/bin/lean
OBJ=/Users/zeng/Lean4D-worktrees/claude/.lake/dev-objects
CONTRACT=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/prototype_outer_induction_contract/objects
PKT=$(python3 -c "import json;print(json.load(open('/Users/zeng/Lean4D-worktrees/integration/coord/dispatch/claude-whitehead-cantor-exit/environment.json'))['LEAN_PATH'])")
DS063=/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-063-compact-radial-clearance/objects
export LEAN_PATH="$CONTRACT:$OBJ:$PKT:$DS063"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$OBJ/$(basename "${f%.lean}").olean" "$@"
