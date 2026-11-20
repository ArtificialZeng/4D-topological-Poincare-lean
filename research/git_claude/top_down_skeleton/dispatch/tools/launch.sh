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
RUNLOG=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/model_runs.jsonl
echo "{\"event\":\"start\",\"task\":\"$1\",\"stem\":\"$STEM\",\"cli\":\"codex\",\"model\":\"gpt-6.2-sol\",\"effort\":\"ultra\",\"worktree\":\"$WT\",\"at\":\"$(cat $D/started-$STEM.txt)\"}" >> $RUNLOG
(
  cd "$WT"
  if [ -n "$THREAD" ]; then
    codex exec resume --dangerously-bypass-approvals-and-sandbox -m gpt-6.2-sol -c 'model_reasoning_effort="ultra"' \
      --json -o "$D/last_message-$STEM.txt" "$THREAD" - < "$D/$PROMPT" > "$D/events-$STEM.jsonl" 2> "$D/stderr-$STEM.txt"
  else
    codex exec --dangerously-bypass-approvals-and-sandbox -C "$WT" -m gpt-6.2-sol -c 'model_reasoning_effort="ultra"' \
      --json -o "$D/last_message-$STEM.txt" - < "$D/$PROMPT" > "$D/events-$STEM.jsonl" 2> "$D/stderr-$STEM.txt"
  fi
  RC=$?; FIN=$(date -u +%Y-%m-%dT%H:%M:%SZ)
  echo "exit=$RC finished=$FIN" > "$D/run-$STEM.txt"
  echo "{\"event\":\"end\",\"task\":\"$1\",\"stem\":\"$STEM\",\"cli\":\"codex\",\"exit\":$RC,\"at\":\"$FIN\"}" >> $RUNLOG
) > /dev/null 2>&1 &!
echo "launched $1 ($STEM) in $WT thread=${THREAD:-new} pid=$!"
