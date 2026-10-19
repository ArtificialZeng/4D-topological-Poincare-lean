#!/usr/bin/env python3
from pathlib import Path
import os,sys,json,subprocess,time
p=Path(__file__).resolve().parent
e=json.loads((p/'environment.json').read_text())
src=(p/(sys.argv[1] if len(sys.argv)>1 else 'TypeSmoke.lean')).resolve()
obj=Path(e['objects']);obj.mkdir(parents=True,exist_ok=True)
env=dict(os.environ);env['LEAN_PATH']=e['LEAN_PATH']
for k in ('LEAN_SYSROOT','LEAN_SRC_PATH'): env.pop(k,None)
cmd=[e['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000',
     '--root='+str(src.parent),str(src),'-o',str(obj/(src.stem+'.olean'))]
t=time.time();r=subprocess.run(cmd,cwd=src.parent,env=env,text=True,capture_output=True)
(p/'type-smoke-output.txt').write_text(r.stdout+r.stderr)
(p/'type-smoke-receipt.json').write_text(json.dumps({'command':cmd,'exit_code':r.returncode,
 'elapsed_seconds':time.time()-t,'output':'type-smoke-output.txt',
 'meaning':'Only proposition specifications and existing API names were checked; requested proofs not provided.'},indent=2)+'\n')
print(r.stdout+r.stderr);print('exit_code:',r.returncode);sys.exit(r.returncode)
