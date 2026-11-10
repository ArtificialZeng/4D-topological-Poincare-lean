#!/usr/bin/env python3
"""Lead tool: push the current heads of the active branches to the PRIVATE GitHub repository as a timestamped
checkpoint (the convention already used on the remote: checkpoint-history/<ts>/branches/<branch>). Never forces, never
touches the remote main. SSH with the existing key; retries on dropped connections; verifies with ls-remote."""
import subprocess, sys, time, json, pathlib
REMOTE = 'git@github.com:ArtificialZeng/4D-topological-Poincare-lean.git'
REPO = '/Users/zeng/Lean4D-worktrees/claude'
ts = sys.argv[1]
branches = sys.argv[2:]
env = dict(__import__('os').environ, GIT_SSH_COMMAND='ssh -o BatchMode=yes -o ConnectTimeout=30 -o ServerAliveInterval=15 -o ServerAliveCountMax=8')
def run(args, timeout=1800):
    try:
        r = subprocess.run(args, cwd=REPO, env=env, capture_output=True, text=True, timeout=timeout)
        return r.returncode, (r.stdout + r.stderr)[-600:]
    except subprocess.TimeoutExpired:
        return 124, 'timeout'
result = {}
specs = [(b, f'refs/heads/{b}:refs/heads/checkpoint-history/{ts}/branches/{b}') for b in branches]
specs.append(('integration (latest)', f'refs/heads/integration:refs/heads/claude/latest-checkpoint-{ts[:8]}'))
for name, spec in specs:
    ok = False
    for attempt in range(1, 9):
        rc, out = run(['git', 'push', '--no-progress', REMOTE, spec])
        print(f'[{name}] attempt {attempt}: rc={rc} {out.strip().splitlines()[-1][:160] if out.strip() else ""}', flush=True)
        if rc == 0: ok = True; break
        time.sleep(min(60, 8 * attempt))
    result[name] = ok
# verification
for attempt in range(1, 7):
    rc, out = run(['git', 'ls-remote', REMOTE], timeout=120)
    if rc == 0: break
    time.sleep(10)
remote = {}
if rc == 0:
    r = subprocess.run(['git', 'ls-remote', REMOTE], cwd=REPO, env=env, capture_output=True, text=True, timeout=180)
    for l in r.stdout.splitlines():
        sha, ref = l.split('\t'); remote[ref] = sha
verify = {}
for name, spec in specs:
    src, dst = spec.split(':')
    local = subprocess.run(['git', 'rev-parse', src], cwd=REPO, capture_output=True, text=True).stdout.strip()
    verify[dst] = dict(local=local, remote=remote.get(dst), match=(remote.get(dst) == local))
    print('VERIFY', dst, 'MATCH' if remote.get(dst) == local else 'MISSING/DIFFERENT', local[:10], flush=True)
pathlib.Path(__file__).with_name('push_result.json').write_text(json.dumps(dict(ts=ts, pushed=result, verify=verify), indent=1))
print('ALL_OK' if all(v['match'] for v in verify.values()) else 'NOT_ALL_OK')
