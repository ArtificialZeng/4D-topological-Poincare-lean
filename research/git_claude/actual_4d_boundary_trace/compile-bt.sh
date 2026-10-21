#!/bin/bash
# CL-ACTUAL-4D-BOUNDARY-TRACE build (dispatch c1a237c59). Own objects in this scope, then the frozen residual-quotient,
# design-complement and depth-design objects, then the exact depth runtime (multi-child objects, union Mathlib overlay,
# Codex's product LEAN_PATH), and LAST the read-only DS168 QuotientEmbedding objects (b487701d3), so nothing is shadowed.
BT=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_4d_boundary_trace
RQ=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/residual_quotient
DC=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement
DD=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design
M=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/multichild_framed
C=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/target_window_signed_quadrant_pasting
Q=/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-168-quotient-embedding/objects
LEAN=$(python3 -c "import json;print(json.load(open('$C/environment/environment.json'))['lean'])")
BASE=$(python3 -c "import json;print(json.load(open('$C/environment/environment.json'))['LEAN_PATH'])")
mkdir -p "$BT/objects"
[ -d "$M/mathlib-objects/Mathlib" ] || "$M/make-mathlib-overlay.sh" >/dev/null
export LEAN_PATH="$BT/objects:$RQ/objects:$DC/objects:$DD/objects:$M/objects:$M/mathlib-objects:$BASE:$Q"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$BT/objects/$(basename "${f%.lean}").olean" "$@"
