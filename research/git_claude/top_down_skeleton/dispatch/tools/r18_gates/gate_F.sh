#!/bin/zsh
# usage: gate_F.sh <worker scope> <GateName> <append file with the lead-written statements> [root names...]
# The lead's gate for task F of round 18 (attack of the Row 10 frame R4.5). Same checks for both models: every constant
# of the worker's modules safe and on the three standard axioms (shared closure walk); the findings restated by the
# lead and proved from the worker's constants only (the append file); the listed findings as roots of the walk.
cd /Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch
scope=$1; gate=$2; app=$3; shift 3
extra=(); for r in "$@"; do extra+=(--root $r); done
date -u +"start %FT%TZ"
LEAD_GATE_MAX_SECONDS=5400 python3 tools/mkgate.py "$scope" "$gate" "$scope/environment/environment.json" \
  --append "$app" "${extra[@]}" 2>&1 \
  | grep -E "ACCEPT|_OK|_PASS|exit_code|error|FAILED|_FAIL|Nonstandard|UNKNOWN|Unsafe|Missing|WORKER_MODULES|WATCHDOG|does not|EXPECT|depends on axioms|sorry" | cut -c1-1200
echo "rc=${pipestatus[1]}"; date -u +"end %FT%TZ"
