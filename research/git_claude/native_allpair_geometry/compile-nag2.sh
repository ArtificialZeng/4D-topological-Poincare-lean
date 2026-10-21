#!/bin/bash
# CL-NATIVE-ALLPAIR-GEOMETRY CP2 build. Own objects first (this scope), then Codex no_ball objects (81b5b9172), then the
# EXACT LEAN_PATH of root's frozen re-shrink scope (Codex native_uniform_pair_tube_shrink 5b1c41b72): its own objects,
# DS176, root pair-tube control, my stage/finite-twist/equal-index, DS173 and the working DS174 environment
# (ending in the frozen native ff37ddebe base). Everything after this scope's objects is read-only.
AG=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_allpair_geometry
NB=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_no_ball_tube_repair
RS=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_uniform_pair_tube_shrink
N=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_relative_critical_swap
LEAN=$(python3 -c "import json;print(json.load(open('$N/environment.json'))['lean'])")
BASE=$(python3 -c "import json;e=json.load(open('$RS/environment/environment.json'));lp=e['LEAN_PATH'];print(lp if isinstance(lp,str) else ':'.join(lp))")
mkdir -p "$AG/objects"
export LEAN_PATH="$AG/objects:$NB/objects:$BASE"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$AG/objects/$(basename "${f%.lean}").olean" "$@"
