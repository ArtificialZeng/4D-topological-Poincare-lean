#!/bin/bash
# Like compile-small2.sh, plus the frozen Codex target-window scope objects (read-only consumer of its contract
# FullProductExists, targetWindowActual and actualWindowHomeo; CX-CLAUDE-TARGET-WINDOW-PRODUCT).
B=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/actual-signed-coface-build
T=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_coface_small_radius_transport/objects
W=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/claude_target_window_product/objects
LEAN=$(python3 -c "import json;print(json.load(open('$B/environment.json'))['lean'])")
BASE=$(python3 -c "import json;print(json.load(open('$B/environment.json'))['LEAN_PATH'])")
export LEAN_PATH="$B/objects:$B/dg-overlay:$T:$W:$BASE"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$B/objects/$(basename "${f%.lean}").olean" "$@"
