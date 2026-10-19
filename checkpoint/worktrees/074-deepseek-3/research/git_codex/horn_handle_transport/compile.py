from pathlib import Path
import os,json,subprocess,sys
w=Path(__file__).resolve().parent;c=json.loads((w/'development/environment.json').read_text());m=sys.argv[1];env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=c['LEAN_PATH'];p=subprocess.run([c['tool'],'-DautoImplicit=false','-DmaxHeartbeats=3000000','--root='+str(w),str(w/(m+'.lean')),'-o',str(w/'development/objects'/(m+'.olean'))],cwd=w,env=env,text=True,capture_output=True);(w/'development'/(m+'.txt')).write_text(p.stdout+p.stderr);print(p.stdout+p.stderr);raise SystemExit(p.returncode)
