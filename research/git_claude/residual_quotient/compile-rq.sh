#!/bin/bash
# CL-ACTUAL-RESIDUAL-QUOTIENT build (dispatch 8b41c350a). Own objects in this scope, then the frozen design-complement
# and depth-design objects, then the exact depth runtime: multi-child objects, union Mathlib overlay, Codex's product
# LEAN_PATH. The library NestedDecomposition/QuotientEnds objects come from the official stable435 bank in that path.
# Everything after this scope's objects is read-only.
RQ=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/residual_quotient
DC=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement
DD=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design
M=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/multichild_framed
C=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/target_window_signed_quadrant_pasting
LEAN=$(python3 -c "import json;print(json.load(open('$C/environment/environment.json'))['lean'])")
BASE=$(python3 -c "import json;print(json.load(open('$C/environment/environment.json'))['LEAN_PATH'])")
mkdir -p "$RQ/objects"
[ -d "$M/mathlib-objects/Mathlib" ] || "$M/make-mathlib-overlay.sh" >/dev/null
export LEAN_PATH="$RQ/objects:$DC/objects:$DD/objects:$M/objects:$M/mathlib-objects:$BASE"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$RQ/objects/$(basename "${f%.lean}").olean" "$@"
