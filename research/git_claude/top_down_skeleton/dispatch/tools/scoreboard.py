#!/usr/bin/env python3
"""Lead tool: render the per-model scoreboard from dispatch/model_runs.jsonl (written by launch.sh / launch_agy.sh)
and dispatch/model_outcomes.jsonl (written by the lead at acceptance: task, stem, percent, verdict, note).
usage: scoreboard.py            -> writes integration/coord/lead/MODEL_SCOREBOARD.md
       scoreboard.py outcome <task> <stem> <percent 0-100> <verdict> <note...>   -> appends one outcome line"""
import json, sys, pathlib, datetime, collections
D = pathlib.Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch')
RUNS, OUT = D / 'model_runs.jsonl', D / 'model_outcomes.jsonl'
if len(sys.argv) > 1 and sys.argv[1] == 'outcome':
    rec = dict(task=sys.argv[2], stem=sys.argv[3], percent=float(sys.argv[4]), verdict=sys.argv[5], note=' '.join(sys.argv[6:]))
    with OUT.open('a') as f: f.write(json.dumps(rec, ensure_ascii=False) + '\n')
    print('recorded', rec); sys.exit(0)
def load(p): return [json.loads(l) for l in p.read_text().splitlines() if l.strip()] if p.exists() else []
runs = collections.OrderedDict()
for e in load(RUNS):
    k = (e['task'], e['stem']); r = runs.setdefault(k, {})
    if e['event'] == 'start': r.update(cli=e['cli'], model=e['model'], effort=e['effort'], start=e['at'])
    else: r.update(end=e['at'], exit=e['exit'])
outs = {(o['task'], o['stem']): o for o in load(OUT)}
T = lambda s: datetime.datetime.strptime(s, '%Y-%m-%dT%H:%M:%SZ')
rows, agg = [], collections.defaultdict(lambda: dict(n=0, done=0, mins=0.0, pct=0.0, scored=0))
for (task, stem), r in runs.items():
    o = outs.get((task, stem)); dur = (T(r['end']) - T(r['start'])).total_seconds() / 60 if 'end' in r and 'start' in r else None
    name = f"{r.get('cli','?')} {r.get('model','?')} {r.get('effort','?')}"
    a = agg[name]; a['n'] += 1
    if dur is not None: a['done'] += 1; a['mins'] += dur
    if o: a['scored'] += 1; a['pct'] += o['percent']
    rows.append(f"| {task} / {stem} | {name} | {r.get('start','')} | {r.get('end','running')} | {'%.0f' % dur if dur is not None else ''} | {r.get('exit','')} | {('%.0f%%' % o['percent']) if o else ''} | {o['verdict'] if o else ''} | {o['note'] if o else ''} |")
lines = ['# Model scoreboard (lead: Claude; started 2026-11-21 on the human\'s instruction)', '',
 'Completion % = share of the frozen targets named in the brief that were delivered as unconditional theorems and passed the lead\'s gate',
 '(exact type, standard three axioms). A compiled reduction to a smaller named statement counts for the part it discharges, as judged by the lead',
 'and stated in the note. Minutes = wall-clock time of the CLI run. Read-only inventory tasks are scored on the deliverable checklist.', '',
 '## Per model', '', '| Model | Runs | Finished | Mean minutes | Scored | Mean completion % |', '|---|---:|---:|---:|---:|---:|']
for name, a in agg.items():
    lines.append(f"| {name} | {a['n']} | {a['done']} | {('%.0f' % (a['mins']/a['done'])) if a['done'] else ''} | {a['scored']} | {('%.0f%%' % (a['pct']/a['scored'])) if a['scored'] else ''} |")
lines += ['', '## Per run', '', '| Task / brief | Model | Start (UTC) | End (UTC) | Minutes | Exit | Completion | Verdict | Note |', '|---|---|---|---|---:|---:|---:|---|---|'] + rows
# paired runs: the same brief given to both CLIs (task names differ by -AGY / -CX)
pairs = collections.OrderedDict()
for (task, stem), r in runs.items():
    key = (task.replace('-AGY', '').replace('-CX', ''), stem)
    pairs.setdefault(key, {})[r.get('cli')] = (task, r, outs.get((task, stem)))
prow, dpct, dmin = [], [], []
def cell(x):
    if not x: return ['', '', '']
    task, r, o = x
    dur = (T(r['end']) - T(r['start'])).total_seconds() / 60 if 'end' in r and 'start' in r else None
    return [('%.0f' % dur) if dur is not None else 'running', ('%.0f%%' % o['percent']) if o else '', (o['verdict'] if o else '')]
for (key, stem), d in pairs.items():
    if 'codex' in d and 'agy' in d:
        c, a = cell(d['codex']), cell(d['agy'])
        prow.append(f"| {key} / {stem} | {c[0]} | {c[1]} | {c[2]} | {a[0]} | {a[1]} | {a[2]} |")
        oc, oa = d['codex'][2], d['agy'][2]
        if oc and oa:
            dpct.append((oc['percent'], oa['percent']))
            if c[0] not in ('', 'running') and a[0] not in ('', 'running'): dmin.append((float(c[0]), float(a[0])))
lines += ['', '## Paired runs (identical brief, separate scopes)', '',
 'Rubric: completion % as above, judged by the lead on the same checklist for both models; a claim that fails the gate scores as not delivered;',
 'violations of the binding rules (frozen statement changed, forbidden token, writing outside the scope) are noted in the verdict.', '',
 '| Brief | Codex min | Codex % | Codex verdict | agy min | agy % | agy verdict |', '|---|---:|---:|---|---:|---:|---|'] + prow
if dpct:
    n = len(dpct); mc = sum(x for x, _ in dpct) / n; ma = sum(y for _, y in dpct) / n
    lines += ['', f'Scored pairs: {n}. Mean completion: Codex {mc:.0f}%, agy {ma:.0f}% (difference {ma - mc:+.0f} points; agy/Codex = {(ma / mc if mc else float("nan")):.2f}).']
    if dmin:
        tc = sum(x for x, _ in dmin) / len(dmin); ta = sum(y for _, y in dmin) / len(dmin)
        lines += [f'Mean minutes on those pairs: Codex {tc:.0f}, agy {ta:.0f}.']
pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/MODEL_SCOREBOARD.md').write_text('\n'.join(lines) + '\n')
print('scoreboard written:', len(rows), 'runs')
