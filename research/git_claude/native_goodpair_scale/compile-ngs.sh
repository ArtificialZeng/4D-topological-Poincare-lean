#!/bin/bash
# CL-NATIVE-GOODPAIR-SCALE build (dispatch 2dfda8f88). LEAN_PATH, in order:
# (1) this scope's objects; (1b) my native_bridge_producer objects (9ff28780b); (2) my native_allpair_geometry objects
# (ed3667129); (3) Codex no_ball objects (81b5b9172);
# (4) the EXACT LEAN_PATH of root's frozen re-shrink scope (5b1c41b72: its objects, DS176, pair-tube control, my
# stage/finite-twist/equal-index, DS173, the working DS174 environment ending in the native ff37ddebe base);
# (5) APPENDED: the prefixes of root's frozen common-epsilon bridge environment (4004130767) not already in (4), in
# that environment's order.
# A bounded check showed that no module or package resolves differently between the two environments. All suppliers
# are read-only.
GS=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_goodpair_scale
BP=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_bridge_producer
AG=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_allpair_geometry
NB=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_no_ball_tube_repair
RS=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_uniform_pair_tube_shrink
BR=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_common_epsilon_bridge
N=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_relative_critical_swap
LEAN=$(python3 -c "import json;print(json.load(open('$N/environment.json'))['lean'])")
PATHS=$(python3 -c "
import json
def lp(p):
    v=json.load(open(p))['LEAN_PATH']; return v.split(':') if isinstance(v,str) else v
rs=lp('$RS/environment/environment.json'); br=lp('$BR/environment/environment.json')
print(':'.join(rs+[x for x in br if x not in rs]))")
mkdir -p "$GS/objects"
export LEAN_PATH="$GS/objects:$BP/objects:$AG/objects:$NB/objects:$PATHS"
unset LEAN_SYSROOT LEAN_SRC_PATH
f="$1"; shift
cd "$(dirname "$f")" && "$LEAN" -DautoImplicit=false -DmaxHeartbeats=8000000 --root="$(dirname "$f")" "$f" -o "$GS/objects/$(basename "${f%.lean}").olean" "$@"
