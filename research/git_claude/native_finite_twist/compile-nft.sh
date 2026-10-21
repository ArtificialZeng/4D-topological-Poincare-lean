#!/bin/bash
# CL-NATIVE-FINITE-TWIST build (dispatch f9f3a63b1). Own objects first (this scope, then my frozen native_equal_index
# b37b1d9cb), then the EXACT LEAN_PATH of Codex's frozen native scope (native_relative_critical_swap/environment.json,
# ff37ddebe). Everything after this scope's objects is read-only; official Lean 4.35.0 from that environment.
FT=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_finite_twist
NE=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index
N=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_relative_critical_swap
LEAN=$(python3 -c "import json;print(json.load(open('$N/environment.json'))['lean'])")
BASE=$(python3 -c "import json;e=json.load(open('$N/environment.json'));lp=e['LEAN_PATH'];print(lp if isinstance(lp,str) else ':'.join(lp))")
mkdir -p "$FT/objects"
export LEAN_PATH="$FT/objects:$NE/objects:$BASE"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$FT/objects/$(basename "${f%.lean}").olean" "$@"
