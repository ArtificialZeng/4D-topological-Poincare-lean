from pathlib import Path
import json,os,subprocess,sys
w=Path(__file__).resolve().parent;cfg=json.loads((w/'development-environment.json').read_text());env={**os.environ,'LEAN_PATH':cfg['LEAN_PATH']}
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
m=sys.argv[1];p=w/(m+'.lean');out=w/'development-objects'/(m+'.olean')
r=subprocess.run([cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(w),str(p),'-o',str(out)],cwd=cfg['cwd'],env=env,capture_output=True,text=True)
(w/(m+'.development.log')).write_text(r.stdout+r.stderr);print(r.stdout+r.stderr);sys.exit(r.returncode)
