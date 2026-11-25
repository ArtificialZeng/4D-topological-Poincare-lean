#!/usr/bin/env python3
"""Companion files of the checkpoint of 2026-11-25 (round 18), written into the directory given as argv[1]:
GATES_R18.txt (the lead's acceptance gates of the round, from the commits on agent/claude), THREADS_R18.txt (every worker
run of the round, from dispatch/model_runs.jsonl, the event streams and dispatch/model_outcomes.jsonl), HEADS.txt."""
import json, os, pathlib, re, subprocess, sys
out = pathlib.Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
W = '/Users/zeng/Lean4D-worktrees'
D = pathlib.Path(f'{W}/claude/research/git_claude/top_down_skeleton/dispatch')
env = dict(os.environ, TZ='UTC')
log = subprocess.run(['git', '-C', f'{W}/claude', 'log', '--since=2026-11-25T00:00:00Z', '--reverse', '--date=format-local:%m-%d %H:%MZ',
                      '--format=%h\t%cd\t%s', 'agent/claude'], capture_output=True, text=True, env=env, check=True).stdout
lines = ['# Acceptance gates of round 18 (commits on agent/claude; gate scopes under research/git_claude/lead_accept/<Gate>)',
         '# commit  time(UTC)  gate  — summary (first 200 characters)']
for l in log.splitlines():
    h, d, s = l.split('\t', 2)
    m = re.match(r'lead acceptance: (\S+) passes \((.*)', s)
    if m: lines.append(f'{h} {d} {m.group(1)} — {m.group(2)[:200]}')
(out / 'GATES_R18.txt').write_text('\n'.join(lines) + '\n')

runs = {}
for l in (D / 'model_runs.jsonl').read_text().splitlines():
    if not l.strip(): continue
    e = json.loads(l)
    if not e['task'].startswith('LEAD-R18-'): continue
    r = runs.setdefault((e['task'], e['stem']), {})
    if e['event'] == 'start': r.update(model=e.get('model', '?'), worktree=e.get('worktree', '?').rsplit('/', 1)[-1], start=e['at'])
    else: r.update(end=e['at'], exit=e['exit'])
outs = {}
p = D / 'model_outcomes.jsonl'
for l in p.read_text().splitlines() if p.exists() else []:
    if l.strip():
        o = json.loads(l); outs[(o['task'], o['stem'])] = o
lines = ['# Worker runs of round 18 (Antigravity CLI): task / brief, worktree, model, start, end, exit, conversation id, lead score, verdict',
         '# resume a conversation with: dispatch/tools/launch_agy.sh <task> <worktree path> <PROMPT file> <conversation id>',
         '# a run without a score is a read-only study (scout or route report) or was not scored']
for (task, stem), r in runs.items():
    conv = '?'
    ev = D / task / f'events-{stem}.jsonl'
    if ev.exists():
        with ev.open(errors='replace') as f:
            m = re.search(r'"conversation_id":"([^"]+)"', f.read(4000))
            if m: conv = m.group(1)
    o = outs.get((task, stem))
    lines.append(f"{task} / {stem} | {r.get('worktree','?')} | {r.get('model','?')} | {r.get('start','?')} | {r.get('end','RUNNING')} | exit {r.get('exit','')} | {conv} | "
                 f"{('%.0f%%' % o['percent']) if o else '—'} | {o['verdict'] if o else '—'}")
(out / 'THREADS_R18.txt').write_text('\n'.join(lines) + '\n')

lines = ['# Branch heads at the checkpoint (local, shared object store)']
for b in ['integration', 'agent/claude', 'agent/codex', 'agent/codex-2', 'agent/codex-3', 'agent/codex-4', 'agent/codex-desk', 'agent/claude-q']:
    h = subprocess.run(['git', '-C', f'{W}/claude', 'rev-parse', b], capture_output=True, text=True).stdout.strip()
    lines.append(f'{b} {h}')
(out / 'HEADS.txt').write_text('\n'.join(lines) + '\n')
print(open(out / 'GATES_R18.txt').read()); print(open(out / 'THREADS_R18.txt').read()); print(open(out / 'HEADS.txt').read())
