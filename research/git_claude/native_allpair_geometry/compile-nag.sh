#!/bin/bash
# CL-NATIVE-ALLPAIR-GEOMETRY build (dispatch 57a1d5134). Own objects first (this scope, my frozen native_equal_index_stage eba288b48,
# native_finite_twist 1b455aa16 and native_equal_index b37b1d9cb), then Codex no_ball objects (81b5b9172), then DeepSeek DS173
# objects (5f40832d3), then the
# EXACT LEAN_PATH of DeepSeek DS174's environment (f53094fe6: DS174/DS172/DS171/DS170/Codex low-handle object
# prefixes followed by the frozen native environment.json LEAN_PATH, ff37ddebe).
# Everything after this scope's objects is read-only; official Lean 4.35.0 from that environment.
AG=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_allpair_geometry
ST=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index_stage
FT=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_finite_twist
NE=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index
D3=/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-173-native-arm-avoidance
NB=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_no_ball_tube_repair
N=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_relative_critical_swap
D4=/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-174-native-common-epsilon-setup
LEAN=$(python3 -c "import json;print(json.load(open('$N/environment.json'))['lean'])")
BASE=$(python3 -c "import json;e=json.load(open('$D4/environment/environment.json'));lp=e['LEAN_PATH'];print(lp if isinstance(lp,str) else ':'.join(lp))")
mkdir -p "$AG/objects"
export LEAN_PATH="$AG/objects:$ST/objects:$FT/objects:$NE/objects:$NB/objects:$D3/objects:$BASE"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$AG/objects/$(basename "${f%.lean}").olean" "$@"
