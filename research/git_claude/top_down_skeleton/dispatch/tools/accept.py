#!/usr/bin/env python3
"""Lead tool: accept a worker scope.
usage: accept.py <dispatch task> <last_message file name> <worker worktree> <scope rel path> <GateName> <summary> proof:target:module ...
Prints the worker's final message, checks the receipts (final exit 0, source hash = current file), forbidden tokens,
the frozen handle-model hashes, runs the lead's gate (mkgate.py, base = the worker scope's environment) and, if the
gate passes, commits the worker scope on the worker's branch and the gate scope on agent/claude.
--reuse-gate (round 18: a gate build takes many minutes on the loaded machine): do not run mkgate.py again; use the
latest build of the gate if its receipt has exit code 0, its source and object hashes match the files on disk, and no
worker object is newer than that build. Every other option is passed to mkgate.py unchanged.
Since round 18 the object of every worker module must also have the hash its last receipt recorded."""
import datetime, json, hashlib, os, pathlib, subprocess, sys, re
task, lm, wt, rel, gate, summary = sys.argv[1:7]; triples = [a for a in sys.argv[7:] if not a.startswith('--superseded=')]
# --superseded=M1,M2: receipts of modules whose source was REMOVED from source/ (renamed by the worker); never excuses a mismatch
superseded = {m for a in sys.argv[7:] if a.startswith('--superseded=') for m in a.split('=', 1)[1].split(',') if m}
# --exclude=M1,M2: modules whose official builds FAILED and which the worker abandoned (source kept as evidence); they must have only
# failing receipts, are left out of the gate's imports, and no other worker module may import them
excluded = {m for a in sys.argv[7:] if a.startswith('--exclude=') for m in a.split('=', 1)[1].split(',') if m}
triples = [t for t in triples if not t.startswith('--exclude=')]
reuse = '--reuse-gate' in triples; triples = [t for t in triples if t != '--reuse-gate']
here = pathlib.Path(__file__).resolve().parent
D = pathlib.Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch') / task
S = pathlib.Path(wt) / rel
print('FINAL MESSAGE:', (D / lm).read_text()[:900].replace('\n', ' | '))
h = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
last = {}
for r in sorted((S / 'build').glob('*.json')):
    d = json.loads(r.read_text())
    if not ('module' in d and 'exit_code' in d and 'source_sha256' in d): print('NOT A RECEIPT (skipped):', r.name); continue
    last.setdefault(d['module'], []).append((d['exit_code'], d['source_sha256'], d.get('olean_sha256')))
bad = []
for m, v in last.items():
    src = S / 'source' / (m + '.lean')
    if m in superseded and not src.exists(): print('SUPERSEDED (source removed):', m); continue
    if m in excluded:
        if any(x[0] == 0 for x in v): bad.append((m, 'excluded module has a passing receipt')); continue
        if any(re.search(r'^import\s+' + re.escape(m) + r'\s*$', f.read_text(), re.M) for f in (S / 'source').glob('*.lean') if f.stem != m):
            bad.append((m, 'excluded module is imported by another module')); continue
        print('EXCLUDED (failed, abandoned):', m); continue
    if not (src.exists() and h(src) == v[-1][1] and v[-1][0] == 0): bad.append((m, [x[0] for x in v])); continue
    obj = S / 'objects' / (m + '.olean')
    if not (obj.exists() and v[-1][2] and h(obj) == v[-1][2]): bad.append((m, 'object differs from the one its last receipt recorded'))
print('RECEIPTS:', {m: [x[0] for x in v] for m, v in last.items()}, 'BAD:', bad)
def _strip_comments(t):  # forbidden tokens are searched in code only (block comments, docstrings and line comments removed)
    out, i, depth = [], 0, 0
    while i < len(t):
        if t.startswith('/-', i): depth += 1; i += 2; continue
        if depth and t.startswith('-/', i): depth -= 1; i += 2; continue
        if depth: out.append('\n' if t[i] == '\n' else ' '); i += 1; continue
        if t.startswith('--', i):
            j = t.find('\n', i); i = len(t) if j < 0 else j; continue
        out.append(t[i]); i += 1
    return ''.join(out)
_hits = []
for _f in sorted((S / 'source').glob('*.lean')):
    for _n, _l in enumerate(_strip_comments(_f.read_text()).splitlines(), 1):
        if re.search(r'\bsorry\b|\badmit\b|^axiom |native_decide|implemented_by|^unsafe ', _l): _hits.append(f'{_f}:{_n}:{_l.strip()[:120]}')
tok = '\n'.join(_hits[:5])
print('FORBIDDEN TOKENS:', tok.strip() or 'none')
print('LINES:', subprocess.run('cat ' + str(S / 'source') + '/*.lean | wc -l', shell=True, capture_output=True, text=True).stdout.strip())
HM = pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model')
fr = subprocess.run(['shasum', '-a', '256', '-c', 'TARGET_FREEZE.sha256'], cwd=HM, capture_output=True, text=True)
print('HANDLE MODEL FREEZE:', 'OK' if fr.returncode == 0 else fr.stdout[-300:])
GS = pathlib.Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept') / gate
if reuse:
    class _G: pass
    g = _G(); g.stderr = ''; recs = sorted((GS / 'build').glob(gate + '-*.json'))
    d = json.loads(recs[-1].read_text()) if recs else {}
    gsrc = GS / 'source' / (gate + '.lean'); gobj = GS / 'objects' / (gate + '.olean')
    why = []
    if not recs: why.append('no gate build found')
    else:
        if d.get('exit_code') != 0: why.append(f"gate exit code {d.get('exit_code')}")
        if not (gsrc.exists() and d.get('source_sha256') == h(gsrc)): why.append('gate source changed since its build')
        if not (gobj.exists() and d.get('olean_sha256') == h(gobj)): why.append('gate object differs from its receipt')
        t0 = datetime.datetime.fromisoformat(d['started_at']).timestamp()
        late = [o.name for o in (S / 'objects').glob('*.olean') if os.path.getmtime(o) >= t0]
        if late: why.append(f'worker objects newer than the gate build: {late[:5]}')
        if json.loads((GS / 'environment/environment.json').read_text()).get('worker_scope') != str(S): why.append('the gate was built for another worker scope')
    g.returncode = 1 if why else 0
    g.stdout = (pathlib.Path(d['log_path']).read_text() if recs else '') + f"\nexit_code={d.get('exit_code')} REUSED gate build {recs[-1].name if recs else None}: " + ('; '.join(why) if why else 'hashes match, no worker object is newer') + '\n' + (f'LEAD_ACCEPT_{gate.upper()}_PASS\n' if not why else '')
else:
    g = subprocess.run(['python3', str(here / 'mkgate.py'), str(S), gate, str(S / 'environment/environment.json')] + triples + [x for m in sorted(excluded) for x in ('--exclude', m)], capture_output=True, text=True)
out = '\n'.join(l[:700] for l in (g.stdout + g.stderr).splitlines() if re.search(r'ACCEPT|WORKER_MODULES|_PASS|_OK|exit_code|error|does not|Missing|Nonstandard|Unsafe|UNKNOWN|FAILED|WATCHDOG', l))
print('GATE:\n' + out[-4000:])
if g.returncode != 0 or bad or tok.strip():
    print('NOT ACCEPTED: nothing committed'); sys.exit(1)
ident = ['-c', 'user.name=Claude lead (LEAD-011)', '-c', 'user.email=claude@local.invalid']
msg = f"{pathlib.Path(rel).name}: {summary} (worker task {task}); every listed proof has exactly its frozen type; receipts checked; accepted by the lead's gate {gate}. The proof text was not read line by line.\n\nThe original theorem is INCOMPLETE.\n\nCo-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>"
subprocess.run(['git', 'add', '-f', rel], cwd=wt, check=True)
subprocess.run(['git'] + ident + ['commit', '-q', '-m', msg, '--', rel], cwd=wt, check=True)
print('WORKER COMMIT:', subprocess.run(['git', 'log', '--oneline', '-1'], cwd=wt, capture_output=True, text=True).stdout.strip()[:70])
C = '/Users/zeng/Lean4D-worktrees/claude'
subprocess.run(['git', 'add', '-f', 'research/git_claude/lead_accept/' + gate], cwd=C, check=True)
subprocess.run(['git'] + ident + ['commit', '-q', '-m', f"lead acceptance: {gate} passes ({summary})\n\nCo-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>"], cwd=C, check=True)
print('GATE COMMIT:', subprocess.run(['git', 'log', '--oneline', '-1'], cwd=C, capture_output=True, text=True).stdout.strip()[:70])
