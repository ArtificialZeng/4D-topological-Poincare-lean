#!/bin/bash
# CL-ACTUAL-DESIGN-COMPLEMENT build (dispatch bce78d710). Own objects in this scope, then the frozen depth-design
# objects, then the exact depth runtime: multi-child objects, union Mathlib overlay, Codex's product LEAN_PATH.
# Everything after this scope's objects is read-only.
DC=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement
DD=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design
M=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/multichild_framed
C=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/target_window_signed_quadrant_pasting
LEAN=$(python3 -c "import json;print(json.load(open('$C/environment/environment.json'))['lean'])")
BASE=$(python3 -c "import json;print(json.load(open('$C/environment/environment.json'))['LEAN_PATH'])")
mkdir -p "$DC/objects"
[ -d "$M/mathlib-objects/Mathlib" ] || "$M/make-mathlib-overlay.sh" >/dev/null
export LEAN_PATH="$DC/objects:$DD/objects:$M/objects:$M/mathlib-objects:$BASE"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$DC/objects/$(basename "${f%.lean}").olean" "$@"
