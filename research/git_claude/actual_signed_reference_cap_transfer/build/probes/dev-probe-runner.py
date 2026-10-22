#!/usr/bin/env python3
"""Scratch probe: same lean + LEAN_PATH as the scope, no receipts. 240 s / 5 GiB self-watchdog."""
import ctypes, json, os, struct, subprocess, sys, time
S = '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_signed_reference_cap_transfer'
cfg = json.load(open(S + '/environment/environment.json'))
src = sys.argv[1]
out = sys.argv[2] if len(sys.argv) > 2 else None
cmd = [cfg['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000', src]
if out: cmd += ['-o', out]
env = dict(os.environ); env['LEAN_PATH'] = cfg['LEAN_PATH']
for k in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'): env.pop(k, None)
lib = ctypes.CDLL('/usr/lib/libproc.dylib'); usage = lib.proc_pid_rusage
usage.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p]; usage.restype = ctypes.c_int
def rss(pid):
    buf = ctypes.create_string_buffer(512)
    if usage(pid, 0, ctypes.byref(buf)) != 0: return 0
    return struct.unpack_from('Q', buf.raw, 64)[0]
t0 = time.time(); peak = 0; reason = None
p = subprocess.Popen(cmd, env=env)
while p.poll() is None:
    peak = max(peak, rss(p.pid))
    if peak > 5368709120: reason = 'RSS'
    elif time.time() - t0 > float(os.environ.get('PROBE_TIMEOUT', '240')): reason = 'TIME'
    if reason: p.kill(); p.wait(); break
    time.sleep(0.25)
print(f'### exit={p.returncode} reason={reason} peak={peak/1e9:.2f}GB time={time.time()-t0:.1f}s')
