#!/bin/bash
# Author build for WhiteheadLongitudeIntersection.lean: official 4.35 banks (same as receipt 32-34 environment) with own objects first.
B=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/longitude-intersection-build
S=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking
LEAN=$(python3 -c "import json;print(json.load(open('$B/environment.json'))['lean'])")
export LEAN_PATH=$(python3 -c "import json;print(json.load(open('$B/environment.json'))['LEAN_PATH'])")
unset LEAN_SYSROOT LEAN_SRC_PATH
f="${1:-$S/WhiteheadLongitudeIntersection.lean}"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$B/objects/$(basename "${f%.lean}").olean" "$@"
