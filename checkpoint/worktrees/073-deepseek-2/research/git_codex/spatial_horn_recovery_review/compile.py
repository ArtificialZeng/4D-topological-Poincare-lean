from pathlib import Path
import json,os,subprocess,sys
W=Path(__file__).resolve().parent;D=W/'development';c=json.loads((D/'environment.json').read_text());m='EmptyGermFrontRecovery';env=os.environ.copy();env['LEAN_PATH']=c['LEAN_PATH'];r=subprocess.run([c['tool'],'-DautoImplicit=false','-DmaxHeartbeats=3000000','--root='+str(W),str(W/(m+'.lean')),'-o',str(D/'objects'/(m+'.olean'))],cwd=W,env=env,capture_output=True,text=True);(D/(sys.argv[1]+'.log')).write_text(r.stdout+r.stderr);print(r.stdout+r.stderr,end='');print('EXIT',r.returncode);sys.exit(r.returncode)
