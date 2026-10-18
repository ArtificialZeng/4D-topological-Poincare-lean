"""Development only. Preserve every complete source snapshot and actual log."""
from pathlib import Path
import hashlib, json, os, subprocess, time
W=Path(__file__).resolve().parent
cfg=json.loads((W/'development-environment.json').read_text())
attempts=W/'development'
attempts.mkdir(exist_ok=True)
n=1+len(list(attempts.glob('attempt-*')))
A=attempts/f'attempt-{n:03}'
A.mkdir()
env=os.environ.copy()
env['LEAN_PATH']=cfg['LEAN_PATH']
env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
rows=[]
for m in ['UniformLocalTimeRelativeSupport','BoundaryStationaryLocalExtension']:
 p=W/(m+'.lean')
 (A/(m+'.source')).write_bytes(p.read_bytes())
 cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000',
      '--root='+str(W),str(p),'-o',str(W/'development-objects'/(m+'.olean'))]
 start=time.monotonic()
 q=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
 log=q.stdout+q.stderr
 (A/(m+'.log')).write_text(log)
 row=dict(module=m,command=cmd,exit_code=q.returncode,output_bytes=len(log.encode()),
          source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),seconds=time.monotonic()-start)
 rows.append(row)
 (A/'runs.json').write_text(json.dumps(rows,indent=2)+'\n')
 print(m,q.returncode,len(log.encode()),flush=True)
 if q.returncode or log:
  print(log,flush=True)
  raise SystemExit(1)
print('DEVELOPMENT_WHOLE2_PASS',flush=True)
