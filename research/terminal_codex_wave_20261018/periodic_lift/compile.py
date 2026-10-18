import json, os, pathlib, subprocess, sys
p=pathlib.Path(__file__).resolve().parent
e=json.loads((p/'environment.json').read_text())
src=sys.argv[1] if len(sys.argv)>1 else 'SmallTorusLift.lean'
name=pathlib.Path(src).stem
env=os.environ.copy(); env['LEAN_PATH']=e['LEAN_PATH']
r=subprocess.run([e['tool'], '-o', str(p/'objects'/f'{name}.olean'), str(p/src)],env=env,cwd=p,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
(p/f'{name}.log').write_text(r.stdout)
print(r.stdout,end='')
sys.exit(r.returncode)
