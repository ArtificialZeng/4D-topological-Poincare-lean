#!/bin/zsh
# usage: gate_A.sh <worker scope> <GateName>   -- the lead's gate for task A of round 18 (same arguments for both models)
# Attempt 2: PlacementGeometry IS in the import closure of I4VCloseI4 (attempt 1), so the union loads importers compiled
# against the other build of that module: every reachable constant of every importer is re-checked by the kernel.
cd /Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch
date -u +"start %FT%TZ"
LEAD_GATE_MAX_SECONDS=5400 python3 tools/mkgate.py "$1" "$2" "$1/environment/environment.json" \
  Poincare4D.H1A.ownH1LeavesR22_holds:Poincare4D.H345.OwnH1LeavesR22:H345Leaves \
  --replace-tail Poincare4D.H1A.exists_anchored_h1Target:Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed:H1Target \
  --drop-hyp Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed:Poincare4D.H345.poincare_of_all_named_leaves_R4:Poincare4D.H345.OwnH1LeavesR22 \
  --recheck-importers PlacementGeometry 2>&1 \
  | grep -E "ACCEPT|_OK|_PASS|exit_code|error|FAILED|_FAIL|Nonstandard|UNKNOWN|Unsafe|Missing|WORKER_MODULES|WATCHDOG|does not" | cut -c1-900
echo "rc=${pipestatus[1]}"; date -u +"end %FT%TZ"
