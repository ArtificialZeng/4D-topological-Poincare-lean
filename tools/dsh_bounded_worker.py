#!/usr/bin/env python3
"""Run one isolated, bounded dsh task. Never marks mathematics accepted.

Uses the already configured DeepSeek route and a per-invocation overlay;
does not edit global dsh settings, existing sessions, credentials or Git.
"""
import argparse
import fcntl
import json
import os
from pathlib import Path
import selectors
import signal
import subprocess
import time


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--worktree', required=True)
    ap.add_argument('--task', required=True)
    ap.add_argument('--prompt', required=True)
    ap.add_argument('--runtime', required=True)
    ap.add_argument('--seconds', type=int, default=1200)
    ap.add_argument('--steps', type=int, default=40)
    ap.add_argument('--output-tokens', type=int, default=80000)
    ap.add_argument('--request-tokens', type=int, default=24000)
    a = ap.parse_args()
    w = Path(a.worktree).resolve(strict=True)
    prompt = Path(a.prompt).resolve(strict=True).read_bytes()
    runtime = Path(a.runtime).resolve()
    runtime.mkdir(mode=0o700, parents=True, exist_ok=False)
    lockpath = runtime.parent / (w.name + '.lock')
    lock = lockpath.open('a+')
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    exe = Path('/Users/zeng/.cache/dsh-npm/_npx/1e7f6d9597241db0/node_modules/.bin/dsh')
    assert exe.exists() and (w / '.git').is_file()
    assert 1 <= a.seconds <= 1200 and 1 <= a.steps <= 40
    assert 1 <= a.request_tokens <= 24000 and 1 <= a.output_tokens <= 80000
    overlay = runtime / 'overlay.yml'
    overlay.write_text('''- id: agent-default-model
  config:
    provider: deepseek-official
    model: deepseek-flash
    reasoningEffort: max
- id: llm-deepseek
  config:
    reasoningEffort: max
    maxTokens: %d
- id: sandbox-policy
  config:
    mode: workspace-write
- id: approval
  config:
    policy: never
- id: permission
  config:
    defaultPreset: workspace-write
    presets:
      workspace-write:
        sandbox: workspace-write
        approval: never
- id: tool-subagent
  disabled: true
- id: tool-subagent-fork
  disabled: true
- id: tool-ralph
  disabled: true
- id: tool-goal
  disabled: true
- id: tool-plugin-manager
  disabled: true
''' % a.request_tokens)
    env = os.environ.copy()
    env['DSH_PERMISSION_MODE'] = 'workspace-write'
    state = dict(task=a.task, worktree=str(w), runner_pid=os.getpid(),
                 state='STARTING', model='deepseek-flash', reasoning='max',
                 provider='deepseek-official', max_seconds=a.seconds,
                 max_steps=a.steps, max_output_tokens=a.output_tokens,
                 steps=0, output_tokens=0, missing_usage_steps=0,
                 proof_accepted=False, automatic_retry=False)
    def save():
        t = runtime / 'state.tmp'
        t.write_text(json.dumps(state, indent=2) + '\n')
        t.replace(runtime / 'state.json')
    save()
    started = time.monotonic()
    stderr = (runtime / 'stderr.txt').open('wb')
    events = (runtime / 'events.jsonl').open('ab', buffering=0)
    argv = [str(exe), '--profile', 'headless', '--patch', str(overlay), '--json', '-']
    child = subprocess.Popen(argv, cwd=w, env=env, stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, stderr=stderr, start_new_session=True)
    child.stdin.write(prompt)
    child.stdin.close()
    state.update(state='RUNNING', pid=child.pid, started_unix=time.time())
    save()
    print(json.dumps(dict(runtime=str(runtime), pid=child.pid, task=a.task)), flush=True)
    sel = selectors.DefaultSelector()
    sel.register(child.stdout, selectors.EVENT_READ)
    buf = b''
    stopped = None
    last_saved = 0
    def stop(reason):
        nonlocal stopped
        if stopped is None and child.poll() is None:
            stopped = time.monotonic()
            state.update(state='STOPPING', stop_reason=reason)
            os.killpg(child.pid, signal.SIGINT)
            save()
    try:
        while child.poll() is None or sel.get_map():
            elapsed = time.monotonic() - started
            if elapsed >= a.seconds:
                stop('WALL_TIME_LIMIT')
            if (runtime / 'stop-request').exists():
                stop('REQUESTED_STOP')
            if stopped is not None and time.monotonic() - stopped > 15 and child.poll() is None:
                os.killpg(child.pid, signal.SIGTERM)
            if stopped is not None and time.monotonic() - stopped > 30 and child.poll() is None:
                os.killpg(child.pid, signal.SIGKILL)
            for key, _ in sel.select(0.5):
                data = os.read(key.fileobj.fileno(), 65536)
                if not data:
                    sel.unregister(key.fileobj)
                    continue
                events.write(data)
                buf += data
                while b'\n' in buf:
                    line, buf = buf.split(b'\n', 1)
                    try:
                        e = json.loads(line)
                    except ValueError:
                        continue
                    if e.get('type') == 'session':
                        state['session_id'] = e.get('sessionId')
                    if e.get('phase') == 'step_start':
                        state['steps'] += 1
                        if state['steps'] > a.steps:
                            stop('STEP_LIMIT')
                    if e.get('phase') == 'step_end':
                        u = e.get('usage')
                        if u is None:
                            state['missing_usage_steps'] += 1
                        else:
                            state['output_tokens'] += u.get('outputTokens', 0)
                        if state['output_tokens'] >= a.output_tokens:
                            stop('OUTPUT_BUDGET_REACHED')
                    if e.get('phase') == 'turn_end':
                        reason = e.get('reason', {})
                        state['turn_reason'] = reason.get('kind')
                        if isinstance(reason.get('error'), dict):
                            state['error_code'] = reason['error'].get('code')
                    if e.get('type') == 'error':
                        state['event_error'] = True
                    if e.get('type') == 'final':
                        (runtime / 'final.txt').write_text(e.get('text', ''))
            if elapsed - last_saved >= 5:
                state['elapsed_seconds'] = round(elapsed, 2)
                save()
                last_saved = elapsed
    except BaseException:
        stop('RUNNER_EXCEPTION')
        try:
            child.wait(timeout=15)
        except subprocess.TimeoutExpired:
            os.killpg(child.pid, signal.SIGTERM)
            child.wait(timeout=15)
        raise
    finally:
        state.update(exit_code=child.wait(), elapsed_seconds=round(time.monotonic()-started, 2))
        state['state'] = ('COMPLETED' if child.returncode == 0 and not stopped
                          and state.get('turn_reason') == 'completed' else 'STOPPED_OR_FAILED')
        save()
        events.close()
        stderr.close()
        print(json.dumps(state), flush=True)


if __name__ == '__main__':
    main()
