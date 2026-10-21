#!/bin/bash
# CL-ACTUAL-MULTICHILD-FRAMED build. Own objects in this scope; read-only reuse of the frozen shrinking build objects,
# the Codex small-radius transport and target-window objects, and the official library (same runtime as
# shrinking/actual-signed-coface-build/compile-small3.sh).
M=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/multichild_framed
B=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/actual-signed-coface-build
T=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_coface_small_radius_transport/objects
W=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/claude_target_window_product/objects
LEAN=$(python3 -c "import json;print(json.load(open('$B/environment.json'))['lean'])")
BASE=$(python3 -c "import json;print(json.load(open('$B/environment.json'))['LEAN_PATH'])")
mkdir -p "$M/objects"
# Union Mathlib overlay (symlinks; see make-mathlib-overlay.sh), needed from MC3 on for the library ActualTreeRegions.
[ -d "$M/mathlib-objects/Mathlib" ] || "$M/make-mathlib-overlay.sh" >/dev/null
export LEAN_PATH="$M/objects:$M/mathlib-objects:$B/objects:$B/dg-overlay:$T:$W:$BASE"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$M/objects/$(basename "${f%.lean}").olean" "$@"
