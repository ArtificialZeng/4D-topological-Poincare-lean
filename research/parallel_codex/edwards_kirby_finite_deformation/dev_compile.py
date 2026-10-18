from pathlib import Path
import json, os, subprocess, sys
W=Path(__file__).resolve().parent
c=json.loads((W/'development-environment.json').read_text())
e=os.environ.copy(); e['LEAN_PATH']=c['LEAN_PATH']; e.pop('LEAN_SYSROOT',None);e.pop('LEAN_SRC_PATH',None)
n=sys.argv[1] if len(sys.argv)>1 else 'FiniteCompactDeformation'
r=subprocess.run([c['tool'],'-DautoImplicit=false','--root='+str(W),str(W/(n+'.lean')),'-o',str(W/'development-objects'/(n+'.olean'))],cwd=c['cwd'],env=e,capture_output=True,text=True)
(W/(n+'.development.log')).write_text(r.stdout+r.stderr);print(r.stdout+r.stderr);sys.exit(r.returncode)
