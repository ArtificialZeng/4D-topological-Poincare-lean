"""Run one explicitly assigned Codex terminal; retain exact launch and exit evidence."""
from pathlib import Path
import datetime, json, subprocess, sys

ROOT = Path(__file__).resolve().parents[3]
task = Path(sys.argv[1]).resolve()
out = task.parent
assert task.is_file()
assert not (out / 'events.jsonl').exists(), 'Do not overwrite or duplicate a run'
cmd = ['codex', 'exec', '--json', '--skip-git-repo-check',
       '-C', str(ROOT), '-s', 'danger-full-access',
       '-c', 'approval_policy="never"',
       '-c', 'model_reasoning_effort="ultra"',
       '-c', 'features.multi_agent=false',
       '-o', str(out / 'FINAL.md'), '-']
record = {'command': cmd, 'task': str(task),
          'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'model': 'inherited local configured gpt-6.1-sol',
          'effort': 'ultra', 'additional_workers_allowed': False}
with (out / 'events.jsonl').open('w') as events, (out / 'stderr.log').open('w') as errors:
    p = subprocess.Popen(cmd, cwd=ROOT, stdin=subprocess.PIPE, stdout=events, stderr=errors, text=True)
    record['pid'] = p.pid
    (out / 'launch.json').write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps({'pid': p.pid, 'task': str(task), 'effort': 'ultra'}), flush=True)
    p.communicate(task.read_text())
    record['exit_code'] = p.returncode
    record['finished_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    (out / 'exit.json').write_text(json.dumps(record, indent=2) + '\n')
    print('terminal completed', p.returncode, flush=True)
    sys.exit(p.returncode)
