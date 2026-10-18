from pathlib import Path
import os, subprocess
w=Path(__file__).resolve().parent;r=w.parents[1];p=r/'stable435/formal';t=r/'toolchains/lean-4.35.0-darwin_aarch64/bin';e=os.environ.copy();e['PATH']=str(t)+':'+e['PATH']
base=subprocess.check_output([str(t/'lake'),'env','printenv','LEAN_PATH'],cwd=p,env=e,text=True).strip()
e['LEAN_PATH']=str(r/'research/native_winding_transport/evidence/objects')+':'+base
f=w/'FreeNormalLoopClassification.lean';q=subprocess.run([str(t/'lean'),'--root='+str(w),str(f),'-o',str(w/'FreeNormalLoopClassification.olean')],cwd=p,env=e,text=True,capture_output=True);log=q.stdout+q.stderr;(w/'check.log').write_text(log);print(log);raise SystemExit(q.returncode)
