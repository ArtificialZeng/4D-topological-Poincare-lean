#!/bin/zsh
# Lead tool: status of the five round 17 lanes (stem per lane as arguments, default PROMPT for all).
W=/Users/zeng/Lean4D-worktrees; T=${0:a:h}
python3 $T/r17_status.py \
  LEAD-R17-H1-I3:${1:-PROMPT}:$W/codex-2/research/git_codex/lead_r17_h1_i3 \
  LEAD-R17-H1-I4S1:${2:-PROMPT}:$W/codex-4/research/git_codex/lead_r17_h1_i4_stage1 \
  LEAD-R17-H1-I4S2:${3:-PROMPT}:$W/codex-4/research/git_codex/lead_r17_h1_i4_stage2 \
  LEAD-R17-H2-FIT:${4:-PROMPT}:$W/codex-3/research/git_codex/lead_r17_h2_fit \
  LEAD-R17-AUDIT:${5:-PROMPT}:$W/claude-q/research/git_codex/lead_r17_residual_audit
uptime | sed 's/.*load/load/'
