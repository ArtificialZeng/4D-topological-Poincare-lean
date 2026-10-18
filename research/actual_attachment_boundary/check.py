from pathlib import Path
import subprocess,os,sys
r=Path(__file__).resolve().parents[2];w=Path(__file__).resolve().parent
env=os.environ.copy();env['LEAN_PATH']=str(w)+':'+str(r/'research/marked_adjunction_boundary')
for n in sys.argv[1:]:
 p=subprocess.run([str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake'),'env','lean','--root='+str(w),'-o',str(w/(n+'.olean')),str(w/(n+'.lean'))],cwd=r/'stable435/formal',env=env,capture_output=True,text=True)
 log=p.stdout+p.stderr;(w/(n+'-check.log')).write_text(log);print(n,p.returncode,log,flush=True)
 if p.returncode:sys.exit(p.returncode)
