#!/bin/bash
# Single-file compile with the CL-WHITEHEAD-CANTOR-EXIT packet's combined LEAN_PATH (read-only object banks) plus
# Claude's dev-objects first; output olean into Claude's dev-objects. Official toolchain, same flags as leancheck.sh.
OLD=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182
LEAN=$OLD/toolchains/lean-4.35.0-darwin_aarch64/bin/lean
OBJ=/Users/zeng/Lean4D-worktrees/claude/.lake/dev-objects
PKT=$(python3 -c "import json;print(json.load(open('/Users/zeng/Lean4D-worktrees/integration/coord/dispatch/claude-whitehead-cantor-exit/environment.json'))['LEAN_PATH'])")
export LEAN_PATH="$OBJ:$PKT"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$OBJ/$(basename "${f%.lean}").olean" "$@"
