#!/bin/bash
# Like compile-small.sh, plus the local DifferentialGeometry overlay (dg-overlay: symlinks to the stable435 DG build and
# the extra planar/local-degree library modules compiled locally from the same stable435 sources).
B=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/actual-signed-coface-build
T=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_coface_small_radius_transport/objects
LEAN=$(python3 -c "import json;print(json.load(open('$B/environment.json'))['lean'])")
BASE=$(python3 -c "import json;print(json.load(open('$B/environment.json'))['LEAN_PATH'])")
export LEAN_PATH="$B/objects:$B/dg-overlay:$T:$BASE"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$B/objects/$(basename "${f%.lean}").olean" "$@"
