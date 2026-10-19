from pathlib import Path
import json,os,subprocess,sys
w=Path(__file__).resolve().parent
cfg=json.loads((w/'development/environment.json').read_text())
e=os.environ.copy();e.pop('LEAN_SYSROOT',None);e.pop('LEAN_SRC_PATH',None);e['LEAN_PATH']=cfg['LEAN_PATH']
r=subprocess.run([cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(w),str(w/'HornGermRepresentatives.lean'),'-o',str(w/'development/objects/HornGermRepresentatives.olean')],env=e,cwd=w,capture_output=True,text=True)
(w/'development'/sys.argv[1]).write_text(r.stdout+r.stderr)
print(r.stdout+r.stderr,end='');sys.exit(r.returncode)
