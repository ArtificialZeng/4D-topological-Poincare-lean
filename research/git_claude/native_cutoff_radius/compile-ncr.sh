#!/bin/bash
# CL-NATIVE-CUTOFF-RADIUS build (dispatch 0c4e98116). Own objects first, then the EXACT LEAN_PATH of Codex's frozen
# native scope (native_relative_critical_swap/environment.json, ff37ddebe), which contains NativeBoundaryFlowAvoidance.
# Read-only; official Lean 4.35.0 from that environment.
CR=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_cutoff_radius
N=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_relative_critical_swap
LEAN=$(python3 -c "import json;print(json.load(open('$N/environment.json'))['lean'])")
BASE=$(python3 -c "import json;e=json.load(open('$N/environment.json'));lp=e['LEAN_PATH'];print(lp if isinstance(lp,str) else ':'.join(lp))")
mkdir -p "$CR/objects"
export LEAN_PATH="$CR/objects:$BASE"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$CR/objects/$(basename "${f%.lean}").olean" "$@"
