#!/bin/bash
# CL-ACTUAL-DEPTH-DESIGN build (dispatch 8bac9e4f6). Own objects in this scope, then the multi-child objects and their
# union Mathlib overlay (see ../multichild_framed/make-mathlib-overlay.sh), then the EXACT dependency LEAN_PATH of
# Codex's actual full product (target_window_signed_quadrant_pasting/environment/environment.json), as the BRIEF says.
# Everything after this scope's objects is read-only.
DD=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design
M=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/multichild_framed
C=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/target_window_signed_quadrant_pasting
LEAN=$(python3 -c "import json;print(json.load(open('$C/environment/environment.json'))['lean'])")
BASE=$(python3 -c "import json;print(json.load(open('$C/environment/environment.json'))['LEAN_PATH'])")
mkdir -p "$DD/objects"
[ -d "$M/mathlib-objects/Mathlib" ] || "$M/make-mathlib-overlay.sh" >/dev/null
export LEAN_PATH="$DD/objects:$M/objects:$M/mathlib-objects:$BASE"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$DD/objects/$(basename "${f%.lean}").olean" "$@"
