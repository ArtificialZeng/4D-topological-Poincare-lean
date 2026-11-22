import datetime as dt, json, os, pathlib, signal, subprocess as sp, sys
cli, tree, thread, raw_run = sys.argv[1:]
run = pathlib.Path(raw_run)
now = lambda: dt.datetime.now(dt.timezone.utc).isoformat()
with (run/'TASK.md').open('rb') as inp, (run/'events.jsonl').open('xb') as out, (run/'stderr.log').open('xb') as err:
    cmd = [cli, '--sandbox', 'workspace-write', '--ask-for-approval', 'never',
           'exec', 'resume', '--json', '-o', str(run/'LAST.md'), thread, '-']
    p = sp.Popen(cmd, cwd=tree, stdin=inp, stdout=out, stderr=err, start_new_session=True)
    (run/'PROCESS.json').write_text(json.dumps({'supervisor_pid':os.getpid(),'cli_pid':p.pid,'started_at':now()})+'\n')
    timed_out = False
    try:
        p.wait(timeout=2400)
    except sp.TimeoutExpired:
        timed_out = True
        os.killpg(p.pid, signal.SIGTERM)
        try:
            p.wait(timeout=15)
        except sp.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            p.wait()
    (run/'EXIT.json').write_text(json.dumps({'exit_code':p.returncode,'finished_at':now(),'time_limit':timed_out})+'\n')
