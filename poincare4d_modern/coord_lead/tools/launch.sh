#!/bin/zsh
# Lead tool: launch (or resume) one CLI worker of wave W2 in the background.
# usage: launch.sh <codex|deepseek> <TASK> [<prompt file, default PROMPT.md>] [<codex thread id to resume>]
# Output in coord_lead/W2/<TASK>/: events-<stem>.jsonl, last_message-<stem>.txt, stderr-<stem>.txt,
# started-<stem>.txt, run-<stem>.txt (written when the session ends).
set -u
P=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern
CLI=$1; TASK=$2; PROMPT=${3:-PROMPT.md}; THREAD=${4:-}
D=$P/coord_lead/W2/$TASK; STEM=${PROMPT:r}
[ -f "$D/$PROMPT" ] || { echo "missing prompt $D/$PROMPT"; exit 2; }
date -u +%Y-%m-%dT%H:%M:%SZ > "$D/started-$STEM.txt"
RUNLOG=$P/coord_lead/W2/runs.jsonl
echo "{\"event\":\"start\",\"task\":\"$TASK\",\"stem\":\"$STEM\",\"cli\":\"$CLI\",\"at\":\"$(cat $D/started-$STEM.txt)\"}" >> $RUNLOG
(
  cd "$P"
  if [ "$CLI" = codex ]; then
    if [ -n "$THREAD" ]; then
      codex exec resume --yolo -m gpt-6.2-sol -c 'model_reasoning_effort="ultra"' \
        --json -o "$D/last_message-$STEM.txt" "$THREAD" - < "$D/$PROMPT" > "$D/events-$STEM.jsonl" 2> "$D/stderr-$STEM.txt"
    else
      codex exec --yolo -C "$P" --skip-git-repo-check -m gpt-6.2-sol -c 'model_reasoning_effort="ultra"' \
        --json -o "$D/last_message-$STEM.txt" - < "$D/$PROMPT" > "$D/events-$STEM.jsonl" 2> "$D/stderr-$STEM.txt"
    fi
  else
    deepseek exec --auto --output-format stream-json "$(cat "$D/$PROMPT")" < /dev/null \
      > "$D/events-$STEM.jsonl" 2> "$D/stderr-$STEM.txt"
  fi
  RC=$?; FIN=$(date -u +%Y-%m-%dT%H:%M:%SZ)
  echo "exit=$RC finished=$FIN" > "$D/run-$STEM.txt"
  echo "{\"event\":\"end\",\"task\":\"$TASK\",\"stem\":\"$STEM\",\"cli\":\"$CLI\",\"exit\":$RC,\"at\":\"$FIN\"}" >> $RUNLOG
) > /dev/null 2>&1 &!
echo "launched $TASK ($CLI, $STEM) thread=${THREAD:-new}"
