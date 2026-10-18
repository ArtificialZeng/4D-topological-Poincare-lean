from pathlib import Path
import os,subprocess
w=Path(__file__).resolve().parent; r=w.parents[1]; t=r/'toolchains/lean-4.35.0-darwin_aarch64/bin'; p=r/'stable435/formal'; o=w/'dev-objects'; o.mkdir(exist_ok=True)
e=os.environ.copy(); e['PATH']=str(t)+':'+e['PATH']; base=subprocess.check_output([str(t/'lake'),'env','printenv','LEAN_PATH'],cwd=p,env=e,text=True).strip(); e['LEAN_PATH']=str(o)+':'+base
for n in ['DumbbellBoundary','DumbbellBoundaryPieces']:
 q=subprocess.run([str(t/'lean'),'--root='+str(w),str(w/(n+'.lean')),'-o',str(o/(n+'.olean'))],cwd=p,env=e,capture_output=True,text=True)
 (w/(n+'-dev.log')).write_text(q.stdout+q.stderr); print(n,q.returncode,flush=True); print(q.stdout+q.stderr,flush=True)
 if q.returncode: raise SystemExit(q.returncode)
