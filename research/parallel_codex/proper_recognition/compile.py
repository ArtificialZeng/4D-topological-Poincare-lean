from pathlib import Path
import os, json, subprocess, sys
work = Path(__file__).resolve().parent
root = work.parents[2]
tool = root / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
old = json.loads((root / 'research/recognition_reduction/evidence/environment.json').read_text())['LEAN_PATH']
base = ':'.join(p for p in old.split(':') if '/research/' not in p)
env = os.environ.copy()
env['LEAN_PATH'] = str(work / 'objects') + ':' + base
(work / 'evidence/environment.json').write_text(json.dumps({'tool':str(tool),'LEAN_PATH':env['LEAN_PATH'],'reused_old_cache':'Only pinned package, reference, and canonical objects from RecognitionReduction environment. No research objects.'},indent=2)+'\n')
p = work / (sys.argv[1] if len(sys.argv)>1 else 'ProperCoreExtension.lean')
cmd = [str(tool), '--root='+str(work), str(p)]
if '--audit' not in sys.argv:
    cmd += ['-o', str(work / 'objects' / (p.stem+'.olean'))]
r = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True)
(work / 'evidence' / (p.stem+'.log')).write_text(r.stdout+r.stderr)
print(r.stdout+r.stderr, end='')
print('exit_code:', r.returncode)
sys.exit(r.returncode)
