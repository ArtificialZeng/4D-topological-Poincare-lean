#!/bin/zsh
# Lead tool: launch or resume one Codex CLI worker in the background.
# usage: launch.sh <dispatch task dir name> <worktree> <prompt file name> [<thread id to resume>]
# The prompt file lives in dispatch/<task>/. Output files get the prompt's stem as a suffix:
#   events-<stem>.jsonl, last_message-<stem>.txt, run-<stem>.txt (written when the session ends), started-<stem>.txt.
set -u
D=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/$1
WT=$2; PROMPT=$3; THREAD=${4:-}
STEM=${PROMPT:r}
[ -f "$D/$PROMPT" ] || { echo "missing prompt $D/$PROMPT"; exit 2; }
[ -d "$WT" ] || { echo "missing worktree $WT"; exit 2; }
date -u +%Y-%m-%dT%H:%M:%SZ > "$D/started-$STEM.txt"
(
  cd "$WT"
  if [ -n "$THREAD" ]; then
    codex exec resume --dangerously-bypass-approvals-and-sandbox -m gpt-6.1-sol -c 'model_reasoning_effort="ultra"' \
      --json -o "$D/last_message-$STEM.txt" "$THREAD" - < "$D/$PROMPT" > "$D/events-$STEM.jsonl" 2> "$D/stderr-$STEM.txt"
  else
    codex exec --dangerously-bypass-approvals-and-sandbox -C "$WT" -m gpt-6.1-sol -c 'model_reasoning_effort="ultra"' \
      --json -o "$D/last_message-$STEM.txt" - < "$D/$PROMPT" > "$D/events-$STEM.jsonl" 2> "$D/stderr-$STEM.txt"
  fi
  echo "exit=$? finished=$(date -u +%Y-%m-%dT%H:%M:%SZ)" > "$D/run-$STEM.txt"
) > /dev/null 2>&1 &!
echo "launched $1 ($STEM) in $WT thread=${THREAD:-new} pid=$!"
