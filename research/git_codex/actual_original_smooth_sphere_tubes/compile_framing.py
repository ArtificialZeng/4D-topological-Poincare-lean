from pathlib import Path
import json, os, subprocess, time, hashlib, sys
p=Path(__file__).resolve().parent
e=json.loads((p/'environment-framing.json').read_text())
(p/'build').mkdir(exist_ok=True)
(p/'objects').mkdir(exist_ok=True)
for n in sys.argv[1:]:
 source=p/(n+'.lean');cmd=[e['lean'],'--root='+str(p),str(source),'-o',str(p/'objects'/(n+'.olean'))]
 t=time.monotonic();r=subprocess.run(cmd,cwd=p,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
 stem=p/'build'/(n+'-'+str(len(list((p/'build').glob(n+'-*.json')))+1).zfill(3))
 stem.with_suffix('.txt').write_text(r.stdout+r.stderr)
 stem.with_suffix('.json').write_text(json.dumps({'command':cmd,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'exit_code':r.returncode,'seconds':time.monotonic()-t,'environment':'environment-framing.json'},indent=2)+'\n')
 output=r.stdout+r.stderr
 print('\n'.join(output.splitlines()[:30]),flush=True);print(n,'EXIT',r.returncode,flush=True)
 if r.returncode:sys.exit(r.returncode)
