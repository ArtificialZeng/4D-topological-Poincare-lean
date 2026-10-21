import hashlib,json,os,subprocess,sys,time
from pathlib import Path
p=Path(__file__).resolve().parent.parent
e=json.loads((p.parent/'actual_finite_raw_boundary_filling/environment.json').read_text())
module=sys.argv[1]
source=p/'source'/(module+'.lean')
attempt=1
while (p/'build'/f'{module}-{attempt:03}.json').exists(): attempt+=1
tag=f'{module}-{attempt:03}'
env=dict(os.environ)
env['LEAN_PATH']=str(p/'build/objects')+':'+e['LEAN_PATH']
env.pop('LEAN_SYSROOT',None)
env.pop('LEAN_SRC_PATH',None)
cmd=[e['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(p/'source'),str(source),'-o',str(p/'build/objects'/(module+'.olean'))]
h=hashlib.sha256(source.read_bytes()).hexdigest()
start=time.monotonic()
r=subprocess.run(cmd,cwd=p/'source',env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
log=p/'build'/(tag+'.log')
log.write_bytes(r.stdout)
receipt={'module':module,'source':str(source),'source_sha256':h,'source_sha256_after':hashlib.sha256(source.read_bytes()).hexdigest(),'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-start,'log':str(log),'compiler':e['lean'],'dependency_rebuild':False}
(p/'build'/(tag+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
if r.returncode: (p/'build'/(tag+'.lean.txt')).write_bytes(source.read_bytes())
print(json.dumps({'attempt':tag,'exit_code':r.returncode,'seconds':receipt['seconds']}))
print(r.stdout.decode())
sys.exit(r.returncode)
