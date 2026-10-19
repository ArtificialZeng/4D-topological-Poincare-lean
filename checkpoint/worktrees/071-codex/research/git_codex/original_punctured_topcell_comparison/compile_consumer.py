#!/usr/bin/env python3
from pathlib import Path
import json,subprocess,os,time,sys,hashlib
p=Path(__file__).resolve().parent
e=json.loads((p/'consumer-environment.json').read_text())
env=os.environ.copy();env['LEAN_PATH']=e['LEAN_PATH']
for name in sys.argv[1:]:
 source=p/(name+'.lean');cmd=[e['lean'],'--root='+str(p),str(source),'-o',str(p/'objects'/(name+'.olean'))]
 t=time.time();r=subprocess.run(cmd,cwd=p,env=env,capture_output=True,text=True)
 b=p/'build';b.mkdir(exist_ok=True);n=len(list(b.glob(name+'-*.json')))+1;stem=b/(name+'-'+str(n).zfill(3))
 stem.with_suffix('.log').write_text(r.stdout+r.stderr)
 stem.with_suffix('.json').write_text(json.dumps({'command':cmd,'LEAN_PATH':e['LEAN_PATH'],'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'exit_code':r.returncode,'seconds':time.time()-t},indent=2))
 print(r.stdout+r.stderr,flush=True);print(name,'EXIT',r.returncode,flush=True)
 if r.returncode:sys.exit(r.returncode)
