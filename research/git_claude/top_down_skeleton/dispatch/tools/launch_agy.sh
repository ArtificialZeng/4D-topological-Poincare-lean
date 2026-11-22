#!/bin/zsh
# Lead tool: launch one Antigravity CLI (agy) worker in the background, print mode, all permissions auto-approved
# (the human's instruction of 2026-11-21: `agy --dangerously-skip-permissions`, model "neon", effort "extra").
# 2026-11-22 (human): the agy model is Claude Opus 5.5 at its top thinking level -> default claude-opus-5-5-high, --effort high;
# AGY_MODEL=<id> overrides (the effort is the suffix of the model id).
# 2026-11-22 14:40Z (human): "额度上限到了赶紧全部换Neon 思考 Extra high模式" — five Opus 5.5 high sessions hit the individual
# quota after 19 minutes (reset 4.5 h); default is gemini-4-neon-xhigh again; AGY_MODEL=claude-opus-5-5-high for Opus.
# usage: launch_agy.sh <dispatch task dir name> <worktree> <prompt file name> [<conversation id to resume>]
# Files: events-<stem>.jsonl (stream-json), last_message-<stem>.txt, run-<stem>.txt, started-<stem>.txt.
set -u
D=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/$1
WT=$2; PROMPT=$3; CONV=${4:-}
STEM=${PROMPT:r}
AGY_MODEL=${AGY_MODEL:-gemini-4-neon-xhigh}; AGY_EFFORT=${AGY_MODEL##*-}
[ -f "$D/$PROMPT" ] || { echo "missing prompt $D/$PROMPT"; exit 2; }
[ -d "$WT" ] || { echo "missing worktree $WT"; exit 2; }
date -u +%Y-%m-%dT%H:%M:%SZ > "$D/started-$STEM.txt"
RUNLOG=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/model_runs.jsonl
echo "{\"event\":\"start\",\"task\":\"$1\",\"stem\":\"$STEM\",\"cli\":\"agy\",\"model\":\"$AGY_MODEL\",\"effort\":\"$AGY_EFFORT\",\"worktree\":\"$WT\",\"at\":\"$(cat $D/started-$STEM.txt)\"}" >> $RUNLOG
(
  cd "$WT"
  if [ -n "$CONV" ]; then
    agy --dangerously-skip-permissions --model "$AGY_MODEL" --effort "$AGY_EFFORT" --conversation "$CONV" --output-format stream-json \
      --print "$(cat "$D/$PROMPT")" > "$D/events-$STEM.jsonl" 2> "$D/stderr-$STEM.txt"
  else
    agy --dangerously-skip-permissions --model "$AGY_MODEL" --effort "$AGY_EFFORT" --output-format stream-json \
      --print "$(cat "$D/$PROMPT")" > "$D/events-$STEM.jsonl" 2> "$D/stderr-$STEM.txt"
  fi
  RC=$?; FIN=$(date -u +%Y-%m-%dT%H:%M:%SZ)
  python3 - "$D/events-$STEM.jsonl" "$D/last_message-$STEM.txt" <<'PY'
import sys, json
last = ''; acc = {}
for line in open(sys.argv[1], errors='replace'):
    try: e = json.loads(line)
    except Exception: continue
    if e.get('event') == 'result':
        r = e.get('result', {}); last = (r.get('response') or '') or last
    elif e.get('event') == 'step_update':
        u = e.get('step_update', {})
        if u.get('step_type') == 'agent_response' and isinstance(u.get('text_delta'), str):
            acc[u.get('step_index')] = acc.get(u.get('step_index'), '') + u['text_delta']
if not last.strip() and acc: last = acc[max(acc)]
open(sys.argv[2], 'w').write(last)
PY
  echo "exit=$RC finished=$FIN" > "$D/run-$STEM.txt"
  echo "{\"event\":\"end\",\"task\":\"$1\",\"stem\":\"$STEM\",\"cli\":\"agy\",\"exit\":$RC,\"at\":\"$FIN\"}" >> $RUNLOG
) > /dev/null 2>&1 &!
echo "launched $1 ($STEM) with agy $AGY_MODEL/$AGY_EFFORT in $WT pid=$!"
