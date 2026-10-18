from pathlib import Path
import json,os,subprocess,sys
W=Path(__file__).resolve().parent;ROOT=W.parents[2]
c=json.loads((ROOT/'research/parallel_codex/edwards_kirby_multi_handle/index-two-deformation-independent/environment.json').read_text())
e=os.environ.copy();e.pop('LEAN_SYSROOT',None);e.pop('LEAN_SRC_PATH',None)
e['LEAN_PATH']=':'.join([str(W/'development-objects'),*[p for p in c['LEAN_PATH'].split(':') if '/research/' not in p]])
n=sys.argv[1];stage=sys.argv[2]
cmd=[c['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W),str(W/(n+'.lean')),'-o',str(W/'development-objects'/(n+'.olean'))]
r=subprocess.run(cmd,cwd=c['cwd'],env=e,capture_output=True,text=True)
(W/(stage+'.log')).write_text(r.stdout+r.stderr)
print(r.stdout+r.stderr);print('exit',r.returncode)
sys.exit(r.returncode)
