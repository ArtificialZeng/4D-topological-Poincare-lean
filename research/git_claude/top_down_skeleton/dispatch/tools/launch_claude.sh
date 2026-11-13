#!/bin/zsh
# Lead tool: launch one Claude Code CLI worker in the background on the human's API key.
# usage: launch_claude.sh <dispatch task dir name> <worktree> <prompt file name> [model] [resume session id]
# - clean environment (env -i): the desktop session's CLAUDE_CODE_* variables make the child report "Credit balance is too low";
# - --bare: skips the saved subscription login; ANTHROPIC_API_KEY comes from the lead's private 0600 key file (never in a repo or a brief);
# - outputs as for launch.sh: events-<stem>.jsonl (stream-json), last_message-<stem>.txt, run-<stem>.txt.
set -u
D=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/$1
WT=$2; PROMPT=$3; MODEL=${4:-claude-opus-5-5}; RESUME=${5:-}
RARGS=(); [ -n "$RESUME" ] && RARGS=(--resume "$RESUME")
KEY=/private/tmp/claude-502/-Users-zeng-Lean4D-worktrees-claude/8d7177f7-d0b0-45ee-ac5f-f61ce3a9d2e1/scratchpad/lead/anthropic_key
STEM=${PROMPT:r}
[ -f "$D/$PROMPT" ] || { echo "missing prompt"; exit 2; }
[ -f "$KEY" ] || { echo "missing key file"; exit 2; }
date -u +%Y-%m-%dT%H:%M:%SZ > "$D/started-$STEM.txt"
(
  cd "$WT"
  env -i HOME="$HOME" PATH="$PATH" TERM=dumb LANG=en_US.UTF-8 ANTHROPIC_API_KEY="$(cat $KEY)" \
    claude --bare -p "${RARGS[@]}" --model "$MODEL" --dangerously-skip-permissions --output-format stream-json --verbose \
    < "$D/$PROMPT" > "$D/events-$STEM.jsonl" 2> "$D/stderr-$STEM.txt"
  rc=$?
  python3 - "$D/events-$STEM.jsonl" "$D/last_message-$STEM.txt" <<'PY'
import json, sys
res = None
for l in open(sys.argv[1]):
    try: d = json.loads(l)
    except Exception: continue
    if d.get('type') == 'result': res = d
if res: open(sys.argv[2], 'w').write(str(res.get('result', '')) + f"\n\n[cost_usd={res.get('total_cost_usd')} is_error={res.get('is_error')}]\n")
PY
  echo "exit=$rc finished=$(date -u +%Y-%m-%dT%H:%M:%SZ)" > "$D/run-$STEM.txt"
) > /dev/null 2>&1 &!
echo "launched $1 ($STEM) in $WT model=$MODEL pid=$!"
