from pathlib import Path
import json,os,subprocess,sys
w=Path(__file__).resolve().parent;c=json.loads((w/'development/environment.json').read_text());e=os.environ.copy();e.pop('LEAN_SYSROOT',None);e['LEAN_PATH']=c['LEAN_PATH']
for m in sys.argv[1:]:
 p=w/(m+'.lean');r=subprocess.run([c['tool'],'-DautoImplicit=false','-DmaxHeartbeats=3000000','--root='+str(w),str(p),'-o',str(w/'development/objects'/(m+'.olean'))],env=e,cwd=w,text=True,capture_output=True);s=r.stdout+r.stderr;(w/'development'/(m+'.log')).write_text(s);print(s);print(m,r.returncode,flush=True)
 if r.returncode:sys.exit(r.returncode)
