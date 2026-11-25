#!/bin/zsh
# usage: gate_B_recheck.sh <worker scope> <GateName>  -- audit gate for task B: the same roots, plus the kernel re-check of
# the reachable importers of PlacementGeometry (the H2 environment resolves build A, the draft object).
cd /Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch
date -u +"start %FT%TZ"
LEAD_GATE_MAX_SECONDS=5400 python3 tools/mkgate.py "$1" "$2" "$1/environment/environment.json" \
  --root Poincare4D.H2N.yChamber_collarData_exists --root Poincare4D.H2N.qChamber_collarData_exists --root Poincare4D.H2N.a3_on_jointR2 \
  --drop-binders Poincare4D.H2N.a3_on_jointR2:Poincare4D.H2N.a3_on_jointR2_of_chambers:hY,hQ \
  --recheck-importers PlacementGeometry 2>&1 \
  | grep -E "ACCEPT|_OK|_PASS|exit_code|error|FAILED|_FAIL|Nonstandard|UNKNOWN|Unsafe|Missing|WORKER_MODULES|WATCHDOG|does not" | cut -c1-900
echo "rc=${pipestatus[1]}"; date -u +"end %FT%TZ"
