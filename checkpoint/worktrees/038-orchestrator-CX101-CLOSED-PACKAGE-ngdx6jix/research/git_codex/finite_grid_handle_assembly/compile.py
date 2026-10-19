from pathlib import Path
import json,os,subprocess,sys
w=Path(__file__).resolve().parent;c=json.loads((w/'development/environment.json').read_text());e=os.environ.copy();e['LEAN_PATH']=c['LEAN_PATH'];e.pop('LEAN_SYSROOT',None);m=sys.argv[1]
cmd=[c['tool'],'-DmaxHeartbeats=3000000','--root='+str(w),str(w/(m+'.lean')),'-o',str(w/'development/objects'/(m+'.olean'))];r=subprocess.run(cmd,env=e,cwd=w,text=True,capture_output=True);(w/'development'/(m+'.log')).write_text(r.stdout+r.stderr);print(r.stdout+r.stderr);raise SystemExit(r.returncode)
