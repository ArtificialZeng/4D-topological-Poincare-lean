from pathlib import Path
import os, json, subprocess, sys
work = Path(__file__).resolve().parent
root = work.parents[2]
tool = root/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
old = json.loads((root/'research/recognition_reduction/evidence/environment.json').read_text())['LEAN_PATH']
env = os.environ.copy()
deps=[work/'objects',work.parent/'proper_equivalence_peer_review/evidence/objects',work.parent/'core_relative_peer_review/evidence/objects',work.parent/'proper_recognition_peer_review/evidence/objects']
env['LEAN_PATH'] = ':'.join(map(str,deps))+':'+':'.join(p for p in old.split(':') if '/research/' not in p)
(work/'evidence/environment.json').write_text(json.dumps({'tool':str(tool),'LEAN_PATH':env['LEAN_PATH']},indent=2)+'\n')
src = work/sys.argv[1]
cmd = [str(tool),'--root='+str(work),str(src)]
if '--audit' not in sys.argv: cmd += ['-o', str(work/'objects'/(src.stem+'.olean'))]
r = subprocess.run(cmd,cwd=work,env=env,capture_output=True,text=True)
(work/'evidence'/(src.stem+'.log')).write_text(r.stdout+r.stderr)
print(r.stdout+r.stderr,end='')
print('exit_code:',r.returncode)
sys.exit(r.returncode)
