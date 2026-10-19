from pathlib import Path
import json,os,subprocess,sys
W=Path(__file__).resolve().parent;D=W/'development';cfg=json.loads((D/'environment.json').read_text());m='NeighborhoodLiftTransport';p=W/(m+'.lean');env=os.environ.copy();env['LEAN_PATH']=cfg['LEAN_PATH']
r=subprocess.run([cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=3000000','--root='+str(W),str(p),'-o',str(D/'objects'/(m+'.olean'))],cwd=W,env=env,capture_output=True,text=True)
(D/(sys.argv[1]+'.log')).write_text(r.stdout+r.stderr);print(r.stdout+r.stderr,end='');print('EXIT',r.returncode);sys.exit(r.returncode)
