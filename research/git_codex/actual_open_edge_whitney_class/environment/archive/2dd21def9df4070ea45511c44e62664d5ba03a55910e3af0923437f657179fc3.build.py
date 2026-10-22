#!/usr/bin/env python3
"""Official Lean, source-bound receipts, streaming logs and an RSS/time watchdog."""
import ctypes, datetime, hashlib, json, os, pathlib, re, struct
import subprocess, sys, threading, time

root = pathlib.Path(__file__).resolve().parent.parent
config_path = root / 'environment/environment.json'
config_bytes = config_path.read_bytes()
config = json.loads(config_bytes)
digest = lambda b: hashlib.sha256(b).hexdigest()
hashof = lambda p: digest(p.read_bytes())
if len(sys.argv) != 2 or sys.argv[1] not in {'OpenEdgeWhitneyTarget','EdgeTangentAlgebra','ActualJoinSheetLine','ActualTubeNormalClass','ActualCornerNormalReading','OriginalJoinLineConsumer','AuditOpenEdgeWhitney','MiddleRibbonSheetLine','SourceRangeTransport','CornerUpperJoinBridge','OriginalOpenEdgeGeometry','WholeMiddleEdgeGeometry','OneCornerUpperJoinBridge','WholeCornerRangeTransport','FullOpenEdgeAssembly','WholeUpperNormalClass','OriginalOpenEdgeGeometryTarget','WholeCornerWhitneyBridge','OriginalOpenEdgeFinal','OriginalOpenEdgeExpandedConsumer'}:
    raise SystemExit('One local module required')
module = sys.argv[1]
source = root / 'source' / (module + '.lean')
before = hashof(source)
config_hash = digest(config_bytes)
for old in (root / 'build').glob(module + '-*.json'):
    receipt = json.loads(old.read_text())
    if receipt.get('watchdog_reason') and receipt['source_sha256'] == before and receipt['environment_sha256'] == config_hash:
        raise SystemExit('Refusing an unchanged previously killed build: ' + str(old))
archive = root / 'environment/archive'
archive.mkdir(exist_ok=True)
config_snapshot = archive / (config_hash + '.json')
config_snapshot.write_bytes(config_bytes)
wrapper_path = pathlib.Path(__file__)
wrapper_bytes = wrapper_path.read_bytes()
wrapper_hash = digest(wrapper_bytes)
wrapper_snapshot = archive / (wrapper_hash + '.build.py')
wrapper_snapshot.write_bytes(wrapper_bytes)
ids = [int(p.stem.rsplit('-', 1)[1]) for p in (root / 'build').glob(module + '-*.json')]
stem = root / 'build' / (module + '-' + str(max(ids, default=0) + 1).zfill(3))
snapshot = stem.with_suffix('.source.lean.txt')
snapshot.write_bytes(source.read_bytes())
log = stem.with_suffix('.log')
command = [config['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
           '--root=' + str(root / 'source'), str(source), '-o', str(root / 'objects' / (module + '.olean'))]
env = dict(os.environ)
env['LEAN_PATH'] = config['LEAN_PATH']
for key in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'):
    env.pop(key, None)
if sys.platform == 'darwin':
    lib = ctypes.CDLL('/usr/lib/libproc.dylib')
    usage = lib.proc_pid_rusage
    usage.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p]
    usage.restype = ctypes.c_int
    def rss(pid):
        buf = ctypes.create_string_buffer(512)
        if usage(pid, 0, ctypes.byref(buf)) != 0:
            raise OSError('proc_pid_rusage failed')
        return struct.unpack_from('Q', buf.raw, 64)[0]
else:
    def rss(pid):
        status = pathlib.Path('/proc') / str(pid) / 'status'
        match = re.search(r'^VmRSS:\s+(\d+) kB', status.read_text(), re.M)
        if not match:
            raise OSError('No VmRSS')
        return int(match.group(1)) * 1024
start = time.time()
reason = None
error = None
peak_rss = 0
try:
    proc = subprocess.Popen(command, cwd=root, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    with log.open('w') as handle:
        def read_output():
            for line in proc.stdout:
                handle.write(line)
                handle.flush()
                print(line, end='', flush=True)
        reader = threading.Thread(target=read_output)
        reader.start()
        while proc.poll() is None:
            try:
                peak_rss = max(peak_rss, rss(proc.pid))
                if peak_rss > config['watchdog']['rss_limit_bytes']:
                    reason = 'RSS_LIMIT'
                elif time.time() - start > config['watchdog']['timeout_seconds']:
                    reason = 'TIME_LIMIT'
            except OSError as exc:
                if proc.poll() is None:
                    reason = 'RSS_MONITOR_UNAVAILABLE'
                    error = repr(exc)
            if reason:
                proc.kill()
                break
            time.sleep(config['watchdog']['poll_seconds'])
        raw_exit = proc.wait()
        reader.join()
        code = (124 if reason == 'TIME_LIMIT' else 137) if reason else raw_exit
        if reason:
            handle.write('\nSELF_WATCHDOG_' + reason + '\n')
            print('SELF_WATCHDOG_' + reason, flush=True)
except OSError as exc:
    code = 127
    raw_exit = None
    error = repr(exc)
    log.write_text(error + '\n')
receipt = dict(module=module, command=command, cwd=str(root),
    started_at=datetime.datetime.fromtimestamp(start, datetime.timezone.utc).isoformat(),
    finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(), exit_code=code,
    raw_exit_code=raw_exit, watchdog_reason=reason, peak_rss_bytes=peak_rss,
    timed_out=reason == 'TIME_LIMIT', source_sha256=before, source_sha256_after=hashof(source),
    source_snapshot=str(snapshot), source_snapshot_sha256=hashof(snapshot),
    log_path=str(log), log_sha256=hashof(log), environment=str(config_path),
    environment_sha256=config_hash, environment_snapshot=str(config_snapshot),
    environment_sha256_after=hashof(config_path), wrapper_sha256=wrapper_hash, wrapper_snapshot=str(wrapper_snapshot),
    wrapper_sha256_after=hashof(wrapper_path), error=error)
if code == 0:
    obj = pathlib.Path(command[-1])
    receipt.update(olean_path=str(obj), olean_sha256=hashof(obj))
stem.with_suffix('.json').write_text(json.dumps(receipt, indent=2) + '\n')
print('exit_code=' + str(code) + ' receipt=' + str(stem.with_suffix('.json')))
sys.exit(code)
