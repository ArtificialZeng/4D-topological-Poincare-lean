from pathlib import Path
import os, subprocess, sys
w=Path(__file__).resolve().parent
r=w.parents[1]
tool=r/'toolchains/lean-4.35.0-darwin_aarch64/bin'
project=r/'stable435/formal'
e=os.environ.copy();e['PATH']=str(tool)+':'+e['PATH']
base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=e,text=True).strip()
deps=[r/'research/parent_sdr_attachment/objects', r/'research/homotopic_parent_attachment/evidence/objects', r/'research/span_parent_homeomorph/objects']
e['LEAN_PATH']=':'.join([str(w)]+list(map(str,deps))+[base])
for name in sys.argv[1:] or ['ParentSDRReplacement','FiniteKinkParentReplacement']:
 p=w/(name+'.lean')
 q=subprocess.run([str(tool/'lean'),'--root='+str(w),str(p),'-o',str(w/(name+'.olean'))],cwd=project,env=e,capture_output=True,text=True)
 s=q.stdout+q.stderr;(w/(name+'-check.log')).write_text(s)
 print(name,q.returncode,s,flush=True)
 if q.returncode: raise SystemExit(q.returncode)
