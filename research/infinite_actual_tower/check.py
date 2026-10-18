from pathlib import Path
import os,subprocess,sys
r=Path(__file__).resolve().parents[2];w=Path(__file__).resolve().parent
b=r/'toolchains/lean-4.35.0-darwin_aarch64/bin';e=os.environ.copy();e['PATH']=str(b)+os.pathsep+e['PATH'];e['LEAN_PATH']=str(w)
for n in sys.argv[1:]:
 c=[str(b/'lake'),'env','lean','-DautoImplicit=false','--root='+str(w),str(w/(n+'.lean')),'-o',str(w/(n+'.olean'))]
 p=subprocess.run(c,cwd=r/'stable435/formal',env=e,capture_output=True,text=True)
 s=p.stdout+p.stderr;(w/(n+'.log')).write_text(s);print(n,p.returncode,s,flush=True)
 if p.returncode:sys.exit(p.returncode)
