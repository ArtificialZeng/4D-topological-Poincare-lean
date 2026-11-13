#!/bin/zsh
# Lead tool: block until dispatch/<task>/run-<stem>.txt exists, then print it and the final message.
D=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/$1
STEM=${2:-PROMPT}
until [ -f "$D/run-$STEM.txt" ]; do sleep 30; done
echo "$1 $(cat $D/run-$STEM.txt)"
if [ -f "$D/last_message-$STEM.txt" ]; then
  cut -c1-900 "$D/last_message-$STEM.txt"
else
  echo "NO FINAL MESSAGE: the session ended without one; end of its event stream:"
  tail -2 "$D/events-$STEM.jsonl" | cut -c1-300
fi
exit 0
