#!/bin/zsh
# Lead tool: launch one Antigravity CLI (agy) worker of wave W2 in the background (print mode, permissions auto-approved).
# usage: launch_agy.sh <TASK> [<prompt file, default PROMPT.md>] [<conversation id to resume>]
# AGY_MODEL overrides the model (default gemini-4-neon-xhigh; the effort is the suffix of the model id).
set -u
P=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern
TASK=$1; PROMPT=${2:-PROMPT.md}; CONV=${3:-}
D=$P/coord_lead/W2/$TASK; STEM=${PROMPT:r}
AGY_MODEL=${AGY_MODEL:-gemini-4-neon-xhigh}; AGY_EFFORT=${AGY_MODEL##*-}
[ -f "$D/$PROMPT" ] || { echo "missing prompt $D/$PROMPT"; exit 2; }
date -u +%Y-%m-%dT%H:%M:%SZ > "$D/started-$STEM.txt"
RUNLOG=$P/coord_lead/W2/runs.jsonl
echo "{\"event\":\"start\",\"task\":\"$TASK\",\"stem\":\"$STEM\",\"cli\":\"agy\",\"model\":\"$AGY_MODEL\",\"at\":\"$(cat $D/started-$STEM.txt)\"}" >> $RUNLOG
(
  cd "$P"
  for TRY in 1 2 3 4 5 6; do
    if [ -n "$CONV" ]; then
      agy --dangerously-skip-permissions --model "$AGY_MODEL" --effort "$AGY_EFFORT" --conversation "$CONV" --output-format stream-json \
        --print "$(cat "$D/$PROMPT")" > "$D/events-$STEM.jsonl" 2> "$D/stderr-$STEM.txt"
    else
      agy --dangerously-skip-permissions --model "$AGY_MODEL" --effort "$AGY_EFFORT" --output-format stream-json \
        --print "$(cat "$D/$PROMPT")" > "$D/events-$STEM.jsonl" 2> "$D/stderr-$STEM.txt"
    fi
    RC=$?
    # the sign-in check sometimes fails at start (network EOF): retry, it did no work
    if [ $RC -ne 0 ] && grep -q "Eligibility check failed" "$D/stderr-$STEM.txt" && [ $(wc -c < "$D/events-$STEM.jsonl") -lt 2000 ]; then
      sleep $((20 + TRY * 10)); continue
    fi
    break
  done
  FIN=$(date -u +%Y-%m-%dT%H:%M:%SZ)
  echo "exit=$RC finished=$FIN" > "$D/run-$STEM.txt"
  echo "{\"event\":\"end\",\"task\":\"$TASK\",\"stem\":\"$STEM\",\"cli\":\"agy\",\"exit\":$RC,\"at\":\"$FIN\"}" >> $RUNLOG
) > /dev/null 2>&1 &!
echo "launched $TASK ($STEM) with agy $AGY_MODEL"
