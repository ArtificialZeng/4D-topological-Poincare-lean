#!/bin/bash
# CL-ACTUAL-4D-FIBER-COMPACTIFICATION build (dispatch eefee34ab). Own objects in this scope, then the frozen 4D
# boundary-trace runtime (compile-bt.sh order), and LAST the read-only DS168 QuotientEmbedding objects (b487701d3) and
# DS167 NestedQuotientExterior objects (7714e7570), so nothing is shadowed.
FC=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_4d_fiber_compactification
BT=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_4d_boundary_trace
RQ=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/residual_quotient
DC=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement
DD=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design
M=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/multichild_framed
C=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/target_window_signed_quadrant_pasting
Q8=/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-168-quotient-embedding/objects
Q7=/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-167-nested-quotient-exterior/objects
LEAN=$(python3 -c "import json;print(json.load(open('$C/environment/environment.json'))['lean'])")
BASE=$(python3 -c "import json;print(json.load(open('$C/environment/environment.json'))['LEAN_PATH'])")
mkdir -p "$FC/objects"
[ -d "$M/mathlib-objects/Mathlib" ] || "$M/make-mathlib-overlay.sh" >/dev/null
export LEAN_PATH="$FC/objects:$BT/objects:$RQ/objects:$DC/objects:$DD/objects:$M/objects:$M/mathlib-objects:$BASE:$Q8:$Q7"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$FC/objects/$(basename "${f%.lean}").olean" "$@"
