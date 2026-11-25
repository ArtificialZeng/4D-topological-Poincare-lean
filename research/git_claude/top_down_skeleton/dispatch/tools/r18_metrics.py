#!/usr/bin/env python3
"""Lead tool (round 18): the measures of the paired comparison, read from the run records and the scopes.

usage: r18_metrics.py            -> one line per run (first leg and continuation separately, then both together)

For each run: model, minutes from launch to final message (`dispatch/<task>/started-<stem>.txt`, `run-<stem>.txt`);
official builds in the gated scope within the run's window (passed / failed / killed by the time cap, and how many
modules passed at their first attempt); probes within the window (passed / failed / killed); minutes from launch to the
LAST passing official build of the window; source lines of the scope at the time of reading. A probe or build belongs
to a run when it finished between that run's launch and its final message (the lead's own pre-launch probes fall out)."""
import datetime, json, pathlib, re

W = '/Users/zeng/Lean4D-worktrees'; G = 'research/git_codex'
D = pathlib.Path(f'{W}/claude/research/git_claude/top_down_skeleton/dispatch')
RUNS = [  # task, stems, gated scope
    ('LEAD-R18-A-N', ['PROMPT'], f'{W}/codex-4/{G}/lead_r18_h1_asm_n/asm', [f'{W}/codex-4/{G}/lead_r18_h1_asm_n']),
    ('LEAD-R18-A-C', ['PROMPT'], f'{W}/codex-2/{G}/lead_r18_h1_asm_c/u1', [f'{W}/codex-2/{G}/lead_r18_h1_asm_c']),
    ('LEAD-R18-B-N', ['PROMPT'], f'{W}/codex/{G}/lead_r18_h2_a3_n', []),
    ('LEAD-R18-B-C', ['PROMPT', 'CONT1'], f'{W}/codex-3/{G}/lead_r18_h2_a3_c', []),
    ('LEAD-R18-C-N', ['PROMPT', 'CONT1'], f'{W}/codex-desk/{G}/lead_r18_h3_pkg_n', []),
    ('LEAD-R18-C-C', ['PROMPT', 'CONT1'], f'{W}/claude-q/{G}/lead_r18_h3_pkg_c', []),
    ('LEAD-R18-D-N', ['PROMPT'], f'{W}/codex-4/{G}/lead_r18_row8_gen_n', []),
    ('LEAD-R18-D-C', ['PROMPT'], f'{W}/codex-2/{G}/lead_r18_row8_gen_c', []),
    ('LEAD-R18-E-N', ['PROMPT'], f'{W}/codex/{G}/lead_r18_h2_b1_n', []),
    ('LEAD-R18-E-C', ['PROMPT'], f'{W}/codex-4/{G}/lead_r18_h2_b1_c', []),
    ('LEAD-R18-F-N', ['PROMPT'], f'{W}/codex-3/{G}/lead_r18_row10_attack_n', []),
    ('LEAD-R18-F-C', ['PROMPT'], f'{W}/codex-2/{G}/lead_r18_row10_attack_c', []),
]
P = lambda s: datetime.datetime.strptime(s, '%Y-%m-%dT%H:%M:%SZ').replace(tzinfo=datetime.timezone.utc).timestamp()

def window(task, stem):
    d = D / task
    if not (d / f'started-{stem}.txt').exists(): return None
    a = P((d / f'started-{stem}.txt').read_text().strip())
    r = (d / f'run-{stem}.txt')
    m = re.search(r'finished=(\S+)', r.read_text()) if r.exists() else None
    return a, (P(m.group(1)) if m else None)

def builds(scope):
    out = []
    for r in sorted(pathlib.Path(scope, 'build').glob('*.json')):
        try: j = json.loads(r.read_text())
        except Exception: continue
        if 'exit_code' not in j or 'finished_at' not in j: continue
        t = datetime.datetime.fromisoformat(j['finished_at']).timestamp()
        out.append((t, j['module'], j['exit_code'], j.get('watchdog_kill')))
    return out

def probes(scope):
    out = []
    rd = pathlib.Path(scope, 'dev/probe/runs')
    for d in sorted(rd.iterdir()) if rd.exists() else []:
        log = d / 'log.txt'
        if not log.exists(): continue
        txt = log.read_text(errors='replace')
        m = re.search(r'exit=(-?\d+) killed=(\w+)', txt[-400:])
        out.append((log.stat().st_mtime, d.name, int(m.group(1)) if m else None, m.group(2) if m else None))
    return out

print('run            model   min   builds pass/fail/kill (first-attempt modules)   probes pass/fail/kill   min to last passing build   lines')
for task, stems, scope, more in RUNS:
    model = 'Neon' if task.endswith('-N') else 'Carbon'
    total = 0.0; allb = builds(scope); allp = [x for s in [scope] + more for x in probes(s)]
    lines = sum(len(p.read_text(errors='replace').splitlines()) for p in pathlib.Path(scope, 'source').glob('*.lean')) if pathlib.Path(scope, 'source').exists() else 0
    first = None
    for stem in stems:
        w = window(task, stem)
        if w is None: continue
        a, b = w
        if first is None: first = a
        end = b if b else datetime.datetime.now(datetime.timezone.utc).timestamp()
        mins = (end - a) / 60; total += mins
        bs = [x for x in allb if a <= x[0] <= end + 5]; ps = [x for x in allp if a <= x[0] <= end + 5]
        seen = {}
        for t, mod, code, kill in sorted(x for x in allb if x[0] <= end + 5): seen.setdefault(mod, []).append(code)
        firsts = sum(1 for mod, cs in seen.items() if cs and cs[0] == 0 and any(x[1] == mod for x in bs))
        okb = [x for x in bs if x[2] == 0]
        lastok = f'{(max(x[0] for x in okb) - a) / 60:6.1f}' if okb else '     -'
        print(f"{task[9:]:5s} {stem:6s} {model:6s} {mins:6.1f}{'' if b else '+'}  builds {len(okb)}/{sum(1 for x in bs if x[2] != 0 and not x[3])}/{sum(1 for x in bs if x[3])} ({firsts} first-attempt)"
              f"   probes {sum(1 for x in ps if x[2] == 0)}/{sum(1 for x in ps if x[2] not in (0, None) and x[3] in (None, 'None'))}/{sum(1 for x in ps if x[3] not in (None, 'None'))}   last ok build {lastok}   lines {lines}")
    if len(stems) > 1 and first is not None:
        print(f"{task[9:]:5s} both   {model:6s} {total:6.1f}  (minutes of both legs together)")
