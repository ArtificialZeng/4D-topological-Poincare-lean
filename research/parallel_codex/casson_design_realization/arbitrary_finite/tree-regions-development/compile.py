from pathlib import Path
import json,os,subprocess,sys
D=Path(__file__).resolve().parent;W=D.parent
C=json.loads((D/'environment.json').read_text());env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=C['LEAN_PATH']
m=sys.argv[1];p=W/(m+'.lean');cmd=[C['tool'],'-DautoImplicit=false','-DmaxHeartbeats=2000000','--root='+str(W),str(p),'-o',str(D/'objects'/(m+'.olean'))]
r=subprocess.run(cmd,cwd=C['cwd'],env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(D/(m+'.log')).write_text(log);print(m,r.returncode,len(log.encode()),flush=True);print(log,end='');raise SystemExit(r.returncode)
