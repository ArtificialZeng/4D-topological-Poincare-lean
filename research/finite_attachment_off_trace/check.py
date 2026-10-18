from pathlib import Path
import os,subprocess
w=Path(__file__).resolve().parent;r=w.parents[1];tool=r/'toolchains/lean-4.35.0-darwin_aarch64/bin';proj=r/'stable435/formal'
e=os.environ.copy();e['PATH']=str(tool)+':'+e['PATH'];base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=proj,env=e,text=True).strip();e['LEAN_PATH']=str(w)+':'+base
p=w/'FiniteAttachmentOffTrace.lean';q=subprocess.run([str(tool/'lean'),'--root='+str(w),str(p),'-o',str(w/'FiniteAttachmentOffTrace.olean')],cwd=proj,env=e,capture_output=True,text=True)
s=q.stdout+q.stderr;(w/'check.log').write_text(s);print(q.returncode,s);raise SystemExit(q.returncode)
