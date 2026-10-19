from pathlib import Path
import json,os,subprocess,sys
W=Path(__file__).resolve().parent;D=W/'development';cfg=json.loads((D/'environment.json').read_text());m=sys.argv[1]
p=W/'snapshots/TowerConsumer.lean' if m=='TowerConsumer' else W/(m+'.lean')
env=os.environ.copy();env['LEAN_PATH']=cfg['LEAN_PATH'];out=D/'objects'/(m+'.olean')
r=subprocess.run([cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=3000000','--root='+str(p.parent),str(p),'-o',str(out)],cwd=W,env=env,capture_output=True,text=True)
(D/(m+'-'+sys.argv[2]+'.log')).write_text(r.stdout+r.stderr);print(r.stdout+r.stderr,end='');print('EXIT',r.returncode);sys.exit(r.returncode)
