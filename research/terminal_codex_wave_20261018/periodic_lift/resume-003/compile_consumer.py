import json, os, pathlib, subprocess, sys
r=pathlib.Path(__file__).resolve().parent
p=r.parent
e=json.loads((r/'consumer-environment.json').read_text())
src=pathlib.Path(sys.argv[1] if len(sys.argv)>1 else 'ParametricAlexander.lean')
if not src.is_absolute(): src=p/src
name=src.stem
env=os.environ.copy(); env['LEAN_PATH']=e['LEAN_PATH']
cmd=[e['tool'], '-o', str(r/'objects'/f'{name}.olean'), str(src)]
proc=subprocess.run(cmd,env=env,cwd=p,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
(r/f'{name}.log').write_text(proc.stdout)
(r/f'{name}.build.json').write_text(json.dumps({'command':cmd,'cwd':str(p),'exit_code':proc.returncode},indent=2)+'\n')
print(proc.stdout,end='')
sys.exit(proc.returncode)
