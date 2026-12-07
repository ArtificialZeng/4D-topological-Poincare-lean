#!/bin/zsh
# Lead tool: keep the Codex lanes of wave W2 working. Every 60 s, for each lane whose latest session has ended:
#   - stop if REPORT.md says CLOSED at its top, or contains "QUESTION FOR LEAD", or the lane has a file HOLD,
#     or MAX continuations were used;
#   - otherwise resume the lane's Codex thread with the next CONTINUE<n>.md (a lead-written one if present,
#     else the generic text below).
# usage: supervise.sh  (runs until the file coord_lead/W2/STOP_SUPERVISOR exists)
set -u
P=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern
W=$P/coord_lead/W2; MAX=${MAX:-10}
LOG=$W/supervisor.log
say() { echo "$(date -u +%Y-%m-%dT%H:%M:%SZ) $*" >> $LOG }
say "supervisor start (max $MAX continuations per lane)"
while [ ! -f $W/STOP_SUPERVISOR ]; do
  for T in S1B S3 P1A P1B P1C; do
    D=$W/$T
    [ -f $D/HOLD ] && continue
    # latest launched stem = newest started-*.txt
    LAST=$(ls -t $D/started-*.txt 2>/dev/null | head -1); [ -z "$LAST" ] && continue
    STEM=${${LAST:t}#started-}; STEM=${STEM%.txt}
    [ -f $D/run-$STEM.txt ] || continue            # still running
    if [ -f $D/REPORT.md ]; then
      if head -5 $D/REPORT.md | grep -q "CLOSED" && ! head -5 $D/REPORT.md | grep -qi "not CLOSED\|REDUCED\|BLOCKED"; then
        [ -f $D/.closed_logged ] || { say "$T reports CLOSED after $STEM — waiting for the lead's gate"; touch $D/.closed_logged }
        continue
      fi
      if [ "$STEM" = PROMPT ]; then NQ=1; else NQ=$(( ${STEM#CONTINUE} + 1 )); fi
      if grep -q "QUESTION FOR LEAD" $D/REPORT.md && [ ! -f $D/CONTINUE$NQ.md ]; then
        [ -f $D/.question_logged_$STEM ] || { say "$T asks the lead after $STEM"; touch $D/.question_logged_$STEM }
        continue
      fi
    fi
    if [ "$STEM" = PROMPT ]; then N=1; else N=$(( ${STEM#CONTINUE} + 1 )); fi
    if [ $N -gt $MAX ]; then
      [ -f $D/.max_logged ] || { say "$T reached $MAX continuations"; touch $D/.max_logged }
      continue
    fi
    THREAD=$(head -c 4000 $D/events-PROMPT.jsonl | grep -o '"thread_id":"[^"]*"' | head -1 | cut -d'"' -f4)
    [ -z "$THREAD" ] && { say "$T no thread id"; continue }
    NEXT=$D/CONTINUE$N.md
    if [ ! -f $NEXT ]; then
      cat > $NEXT <<EOF
LEAD to W2-$T (continuation $N, automatic). Your last session ended with the task not CLOSED. A reduction is a
checkpoint, not the end. Re-read coord_lead/RULES.md and coord_lead/W2/INTERFACE_NOTES.md (binding lead decisions are
marked LEAD), then continue in this same session:
1. Prove the residual hypotheses of your acceptance theorem one at a time, hardest first, each as a compiled theorem;
   after each one shrink the hypothesis list of Poincare4DModern/Accept/$T.lean and rebuild it. The target is the frozen
   obligation (or its adopted _v2) with NO hypotheses.
2. A residual may be split further only into strictly smaller named Props, and only together with a compiled proof of
   at least one piece in the same step. No new packaging layers without new mathematics proved. A residual you find
   false is replaced at once under "decision 4" of INTERFACE_NOTES.md (no question to the lead needed).
3. Do not end your turn while a residual remains, unless a decision of the lead is needed; then write the precise
   question at the top of REPORT.md under "QUESTION FOR LEAD" and stop. Expect to work for many hours; one build at a
   time; keep REPORT.md current (replace, do not append duplicates) after every closed residual, with a first line
   "STATUS: REDUCED (k residuals: names)" or "STATUS: CLOSED".
EOF
    fi
    say "$T resume $N (thread $THREAD) after $STEM: $(cat $D/run-$STEM.txt)"
    $P/coord_lead/tools/launch.sh codex $T CONTINUE$N.md $THREAD >> $LOG 2>&1
    sleep 5
  done
  sleep 60
done
say "supervisor stop"
