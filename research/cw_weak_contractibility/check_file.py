from pathlib import Path
import os,subprocess,sys
s=Path(__file__).resolve().parent;r=s.parents[1]
e=os.environ.copy();e['PATH']=str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin')+':'+e['PATH']
b=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=r/'stable435/formal',env=e,text=True).strip()
e['LEAN_PATH']=str(s)+':'+str(s/'port')+':'+b
f=s/(sys.argv[1]+'.lean')
p=subprocess.run([str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),'--root='+str(s),str(f),'-o',str(f.with_suffix('.olean'))],cwd=r/'stable435/formal',env=e,text=True,capture_output=True)
(s/(sys.argv[1]+'.log')).write_text(p.stdout+p.stderr);print(p.stdout+p.stderr,end='');raise SystemExit(p.returncode)
