"""One authorized Codex CLI worker, with persistent observable process evidence."""
from pathlib import Path
import datetime, json, shutil, subprocess, sys

BASE = Path(__file__).resolve().parent
name = sys.argv[1]
assert name in {'casson_relative', 'proper_recognition'}
work = BASE/name
state = work/'run-state.json'
assert not state.exists(), 'Inspect the existing live or terminal handle; never duplicate a worker.'
cmd = [shutil.which('codex'), '-a', 'never', 'exec', '--sandbox', 'workspace-write',
       '--skip-git-repo-check', '--json', '--color', 'never', '-C', str(work),
       '-o', str(work/'final-message.md'), '-']
now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
with (work/'TASK.md').open() as inp, (work/'events.jsonl').open('w') as out, (work/'stderr.log').open('w') as err:
    p = subprocess.Popen(cmd, stdin=inp, stdout=out, stderr=err, cwd=work)
    record = dict(name=name, pid=p.pid, status='running', started_utc=now(), command=cmd,
                  model_override=None, configuration='Existing configured CLI model and effort retained.')
    state.write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(name=name,pid=p.pid,status='running')),flush=True)
    code = p.wait()
record.update(status='completed' if code==0 else 'failed', exit_code=code, finished_utc=now())
for line in (work/'events.jsonl').read_text().splitlines():
    try:
        event=json.loads(line)
    except json.JSONDecodeError:
        continue
    if event.get('type')=='thread.started':
        record['thread_id']=event.get('thread_id')
state.write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record),flush=True)
raise SystemExit(code)
