#!/bin/zsh
# usage: gate_D.sh <worker scope> <GateName> "<type text of multiPortGeometryR2>" [extra --root names...]
# The lead's gate for task D of round 18. Same checks for both models: T1 derived from the accepted constant; the four
# graded lemmas and T2 as roots of the shared walk; kernel re-check of the reachable importers of PlacementGeometry.
cd /Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch
SP=/private/tmp/claude-502/-Users-zeng-Lean4D-worktrees-claude/8d7177f7-d0b0-45ee-ac5f-f61ce3a9d2e1/scratchpad
scope=$1; gate=$2; t2=$3; shift 3
extra=(); for r in "$@"; do extra+=(--root $r); done
date -u +"start %FT%TZ"
LEAD_GATE_MAX_SECONDS=5400 python3 tools/mkgate.py "$scope" "$gate" "$scope/environment/environment.json" \
  --drop-binders 'Poincare4D.A9G.generalCollarGeometryR2:Poincare4D.A9Y.unaryCollarGeometryR2:hport,k₀,hk' \
  --prelude-file $SP/prelude_D.lean --expect Poincare4D.A9G.multiPortGeometryR2 "$t2" \
  --root Poincare4D.A9G.collarCore_disjoint --root Poincare4D.A9G.joinedTorus_disjoint_collarCore \
  --root Poincare4D.A9G.collarCore_normalCrossings_general --root Poincare4D.A9G.collarCore_based "${extra[@]}" \
  --import A9ZInhabitantsR2 --recheck-importers PlacementGeometry 2>&1 \
  | grep -E "ACCEPT|_OK|_PASS|exit_code|error|FAILED|_FAIL|Nonstandard|UNKNOWN|Unsafe|Missing|WORKER_MODULES|WATCHDOG|does not|EXPECT" | cut -c1-900
echo "rc=${pipestatus[1]}"; date -u +"end %FT%TZ"
