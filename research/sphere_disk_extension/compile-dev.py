from pathlib import Path
import os,subprocess
r=Path(__file__).resolve().parents[2];p=r/'stable435/formal';t=r/'toolchains/lean-4.35.0-darwin_aarch64/bin';w=Path(__file__).resolve().parent
e=os.environ.copy();e['PATH']=str(t)+':'+e['PATH'];e['LEAN_PATH']=str(w/'objects')+':'+subprocess.check_output([str(t/'lake'),'env','printenv','LEAN_PATH'],cwd=p,env=e,text=True).strip()
for n in ['StereographicCompactification','SphereDiskExtension']:
 a=subprocess.run([str(t/'lean'),'--root='+str(w),str(w/(n+'.lean')),'-o',str(w/'objects'/(n+'.olean'))],cwd=p,env=e,text=True,capture_output=True)
 (w/(n+'-dev.log')).write_text(a.stdout+a.stderr)
 print(n,'EXIT',a.returncode,flush=True);print(a.stdout+a.stderr,flush=True)
 if a.returncode:raise SystemExit(a.returncode)
