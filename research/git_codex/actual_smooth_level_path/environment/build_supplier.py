#!/usr/bin/env python3
"""Compile only two required uncached unchanged named path APIs, inside this scope."""
import datetime,hashlib,json,os,pathlib,subprocess,sys,time
root=pathlib.Path(__file__).resolve().parent.parent
config_path=root/'environment/environment.json';config=json.loads(config_path.read_text())
source_root=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
if len(sys.argv)!=2 or sys.argv[1]not in ['Regularity','Reparametrization']:raise SystemExit('Only the two named unchanged path APIs')
name=sys.argv[1];module='DifferentialGeometry.Topology.Manifold.Path.'+name
source=source_root/pathlib.Path(*module.split('.')).with_suffix('.lean')
obj=root/'objects'/pathlib.Path(*module.split('.')).with_suffix('.olean');obj.parent.mkdir(parents=True,exist_ok=True)
ids=[int(p.stem.rsplit('-',1)[1])for p in(root/'build').glob('ReusePath'+name+'-*.json')];stem=root/'build'/('ReusePath'+name+'-'+str(max(ids,default=0)+1).zfill(3))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();snapshot=stem.with_suffix('.source.lean.txt');snapshot.write_bytes(source.read_bytes());before=sha(source)
command=[config['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(source_root),str(source),'-o',str(obj)]
env=dict(os.environ);env['LEAN_PATH']=config['LEAN_PATH']
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
start=time.time();timed_out=False;error=None
try:
 p=subprocess.run(command,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240);code=p.returncode;output=p.stdout
except subprocess.TimeoutExpired as e:
 code=124;timed_out=True;output=e.stdout or '';output=output.decode(errors='replace')if isinstance(output,bytes)else output;output+='\nBUILD_TIMEOUT_240_SECONDS\n'
except OSError as e:code=127;error=repr(e);output=error+'\n'
log=stem.with_suffix('.log');log.write_text(output)
r={'module':module,'supplier_compile':True,'command':command,'cwd':str(root),'started_at':datetime.datetime.fromtimestamp(start,datetime.timezone.utc).isoformat(),'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':code,'timed_out':timed_out,'source_path':str(source),'source_sha256':before,'source_sha256_after':sha(source),'source_snapshot':str(snapshot),'source_snapshot_sha256':sha(snapshot),'log_path':str(log),'log_sha256':sha(log),'environment':str(config_path),'environment_sha256':sha(config_path),'error':error}
if code==0:r.update(olean_path=str(obj),olean_sha256=sha(obj))
stem.with_suffix('.json').write_text(json.dumps(r,indent=2)+'\n');print(output,end='');print('exit_code='+str(code)+' receipt='+str(stem.with_suffix('.json')));sys.exit(code)
