from pathlib import Path
import subprocess, datetime, json, shutil
base = Path(__file__).resolve().parent
work = base / 'proper_recognition'
state = work / 'run-state-round8.json'
assert not state.exists(), 'Inspect exact prior round-eight handle before restarting.'
old = json.loads((work / 'run-state-round7.json').read_text())
assert old['status'] == 'completed' and old['exit_code'] == 0
cmd = [shutil.which('codex'), '-a', 'never', 'exec', '--sandbox', 'workspace-write',
       '--skip-git-repo-check', '--color', 'never', '-C', str(work), 'resume',
       old['thread_id'], '--json', '-o', str(work / 'final-message-round8.md'), '-']
now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
with (work / 'TASK-round8.md').open() as inp, (work / 'events-round8.jsonl').open('w') as out, (work / 'stderr-round8.log').open('w') as err:
    p = subprocess.Popen(cmd, stdin=inp, stdout=out, stderr=err, cwd=work)
    d = {'thread_id': old['thread_id'], 'pid': p.pid, 'started_utc': now(), 'status': 'running', 'command': cmd}
    state.write_text(json.dumps(d, indent=2) + '\n')
    print(json.dumps(d), flush=True)
    code = p.wait()
d.update(status='completed' if code == 0 else 'failed', exit_code=code, finished_utc=now())
state.write_text(json.dumps(d, indent=2) + '\n')
print(json.dumps(d), flush=True)
raise SystemExit(code)
