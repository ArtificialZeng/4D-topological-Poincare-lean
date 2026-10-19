#!/bin/bash
# Single-file compile for WhiteheadUpperDiagonal.lean: Claude's dev-objects, then the read-only CL-WHITEHEAD-CANTOR-EXIT
# packet LEAN_PATH, then the read-only DS063 objects (CompactRadialClearance). Output olean into Claude's dev-objects.
OLD=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182
LEAN=$OLD/toolchains/lean-4.35.0-darwin_aarch64/bin/lean
OBJ=/Users/zeng/Lean4D-worktrees/claude/.lake/dev-objects
PKT=$(python3 -c "import json;print(json.load(open('/Users/zeng/Lean4D-worktrees/integration/coord/dispatch/claude-whitehead-cantor-exit/environment.json'))['LEAN_PATH'])")
DS063=/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-063-compact-radial-clearance/objects
export LEAN_PATH="$OBJ:$PKT:$DS063"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$OBJ/$(basename "${f%.lean}").olean" "$@"
