#!/usr/bin/env python3
"""Scratch probe: same lean + LEAN_PATH as the scope, no receipts, 240 s / 5 GiB self-watchdog.
EVERY run is archived as runs/NNN-<stem>.lean + runs/NNN-<stem>.log (source snapshot taken BEFORE the run)."""
import ctypes, json, os, shutil, struct, subprocess, sys, time
S = os.environ.get('PROBE_SCOPE', '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_stage_positive_boundary_successor')
here = os.path.dirname(os.path.abspath(__file__))
cfg = json.load(open(S + '/environment/environment.json'))
src = sys.argv[1]
runs = os.path.join(here, 'runs'); os.makedirs(runs, exist_ok=True)
n = 1 + max([int(f.split('-')[0]) for f in os.listdir(runs) if f[:3].isdigit()] or [0])
stem = os.path.join(runs, f'{n:03d}-' + os.path.splitext(os.path.basename(src))[0])
shutil.copyfile(src, stem + '.lean')
cmd = [cfg['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000', src]
env = dict(os.environ); env['LEAN_PATH'] = cfg['LEAN_PATH']
for k in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'): env.pop(k, None)
lib = ctypes.CDLL('/usr/lib/libproc.dylib'); usage = lib.proc_pid_rusage
usage.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p]; usage.restype = ctypes.c_int
def rss(pid):
    buf = ctypes.create_string_buffer(512)
    if usage(pid, 0, ctypes.byref(buf)) != 0: return 0
    return struct.unpack_from('Q', buf.raw, 64)[0]
t0 = time.time(); peak = 0; reason = None
with open(stem + '.log', 'w') as log:
    log.write(f'### scope={S}\n'); log.flush()
    p = subprocess.Popen(cmd, env=env, stdout=log, stderr=subprocess.STDOUT)
    while p.poll() is None:
        peak = max(peak, rss(p.pid))
        if peak > 8589934592: reason = 'RSS'
        elif time.time() - t0 > float(os.environ.get('PROBE_TIMEOUT', '240')): reason = 'TIME'
        if reason: p.kill(); p.wait(); break
        time.sleep(0.25)
    log.write(f'### exit={p.returncode} reason={reason} peak={peak/1e9:.2f}GB time={time.time()-t0:.1f}s\n')
print(open(stem + '.log').read()[-20000:])
print('### archived', stem)
