from pathlib import Path
import json,os,subprocess,time
w=Path(__file__).resolve().parents[1]; c=json.loads((w/'development/environment.json').read_text());env=os.environ.copy();env['LEAN_PATH']=c['LEAN_PATH'];env.pop('LEAN_SYSROOT',None)
p=w/'CollarGermCompression.lean';cmd=[c['lean'],'-DmaxHeartbeats=3000000','--root='+str(w),str(p),'-o',str(w/'development/objects/CollarGermCompression.olean')]
r=subprocess.run(cmd,env=env,cwd=w,text=True,capture_output=True);out=r.stdout+r.stderr;(w/'development/compile.log').write_text(out);print(out);print('EXIT',r.returncode)
