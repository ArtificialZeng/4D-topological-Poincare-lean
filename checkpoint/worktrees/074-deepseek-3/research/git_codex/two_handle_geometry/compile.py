from pathlib import Path
import json,os,subprocess,sys
w=Path(__file__).resolve().parent
c=json.loads((w/'development/environment.json').read_text());e=os.environ.copy();e['LEAN_PATH']=c['LEAN_PATH'];e.pop('LEAN_SYSROOT',None)
m=sys.argv[1];p=subprocess.run([c['tool'],'-DmaxHeartbeats=2000000','--root='+str(w),str(w/(m+'.lean')),'-o',str(w/'development/objects'/(m+'.olean'))],cwd=w,env=e,text=True,capture_output=True)
(w/'development'/(m+'.log')).write_text(p.stdout+p.stderr);print(p.stdout+p.stderr);raise SystemExit(p.returncode)
