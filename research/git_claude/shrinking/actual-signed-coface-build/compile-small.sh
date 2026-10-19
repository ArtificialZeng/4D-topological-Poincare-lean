#!/bin/bash
# Author build for the small-radius psi files: my objects first, then the Codex small-radius transport objects
# (proof 61d69555, root note b9979d321), then the existing packet environment.
B=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/actual-signed-coface-build
T=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_coface_small_radius_transport/objects
LEAN=$(python3 -c "import json;print(json.load(open('$B/environment.json'))['lean'])")
BASE=$(python3 -c "import json;print(json.load(open('$B/environment.json'))['LEAN_PATH'])")
export LEAN_PATH="$B/objects:$T:$BASE"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$B/objects/$(basename "${f%.lean}").olean" "$@"
