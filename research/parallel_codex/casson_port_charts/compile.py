from pathlib import Path
import json, os, subprocess, sys
work = Path(__file__).resolve().parent
root = work.parents[2]
cfg = json.loads((work.with_name('casson_page_round7_peer_review') / 'evidence/environment.json').read_text())
obj = work / 'objects'
obj.mkdir(exist_ok=True)
env = os.environ.copy()
env['LEAN_PATH'] = str(obj) + os.pathsep + cfg['LEAN_PATH']
tool = root / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
name = sys.argv[1] if len(sys.argv) > 1 else 'PortPhase'
result = subprocess.run([str(tool), '--root=' + str(work), str(work / (name + '.lean')),
    '-o', str(obj / (name + '.olean'))], cwd=root / 'stable435/formal', env=env,
    capture_output=True, text=True)
log = result.stdout + result.stderr
(work / (name + '.log')).write_text(log)
print(log, end='')
print('exit', result.returncode)
raise SystemExit(result.returncode)
