from pathlib import Path
import datetime
import json
import os
import subprocess
import sys

base = Path(__file__).resolve().parent
name = sys.argv[1]
policy = json.loads((base / 'model-policy.json').read_text())
row = next(x for x in policy['workers'] if x['worker'] == name)
d = base / name
r = d / (sys.argv[2] if len(sys.argv) > 2 else 'resume-002')
current = json.loads((d / 'process.json').read_text())
(r / 'previous-process.json').write_text(json.dumps(current, indent=2) + '\n')
try:
    os.kill(current['pid'], 0)
except ProcessLookupError:
    pass
else:
    raise RuntimeError('Previous writer is still alive; refusing concurrent resume')
model, effort = row['model'], row['effort']
assert (model, effort) in [('gpt-6.1-sol', 'max'), ('gpt-6-astra', 'xhigh'), ('gpt-6-astra', 'ultra')]
cmd = [
    '/Users/zeng/.npm-global/bin/codex',
    '-c', 'forced_login_method="chatgpt"',
    '-c', f'model_reasoning_effort="{effort}"',
    '-c', 'approval_policy="never"',
    '-c', 'sandbox_mode="workspace-write"',
    'exec', 'resume', '--model', model, '--skip-git-repo-check', '--json',
    '--output-last-message', str(r / 'FINAL.txt'), row['thread_id'], '-'
]
env = os.environ.copy()
for key in ['OPENAI_API_KEY', 'CODEX_API_KEY']:
    env.pop(key, None)
with (r / 'events.jsonl').open('w') as out, (r / 'stderr.log').open('w') as err, (r / 'RESUME.md').open() as inp:
    p = subprocess.Popen(cmd, cwd=d, env=env, stdin=inp, stdout=out, stderr=err)
    record = {
        'pid': p.pid, 'command': cmd, 'cwd': str(d), 'model': model,
        'reasoning_effort': effort, 'thread_id': row['thread_id'],
        'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'events': str(r / 'events.jsonl'), 'previous': str(r / 'previous-process.json')
    }
    (r / 'process.json').write_text(json.dumps(record, indent=2) + '\n')
    (d / 'process.json').write_text(json.dumps(record, indent=2) + '\n')
    print('resumed', name, 'pid', p.pid, 'model', model, 'effort', effort, flush=True)
    code = p.wait()
    (r / 'exit.json').write_text(json.dumps({
        'exit_code': code,
        'finished_utc': datetime.datetime.now(datetime.timezone.utc).isoformat()
    }, indent=2) + '\n')
    print('finished', name, 'exit', code, flush=True)
    sys.exit(code)
