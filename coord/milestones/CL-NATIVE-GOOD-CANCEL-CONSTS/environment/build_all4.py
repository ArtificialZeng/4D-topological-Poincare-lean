#!/usr/bin/env python3
import pathlib,json,datetime,hashlib,os,subprocess,sys,time
root=pathlib.Path(__file__).resolve().parent.parent
cp=root/'environment/environment.all4.json';cfg=json.loads(cp.read_text());module=sys.argv[1]
source=pathlib.Path(cfg['sources'][module]);hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ids=[int(p.stem.rsplit('-',1)[1]) for p in (root/'build').glob(module+'-*.json')];stem=root/'build'/(module+'-'+str(max(ids,default=0)+1).zfill(3))
snap=stem.with_suffix('.source.lean.txt');snap.write_bytes(source.read_bytes());before=hashof(source)
obj=root/'objects'/(module+'.olean');cmd=[cfg['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(source.parent),str(source),'-o',str(obj)]
env=dict(os.environ);env['LEAN_PATH']=cfg['LEAN_PATH']
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
start=datetime.datetime.now(datetime.timezone.utc);proc=subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
log=stem.with_suffix('.log');log.write_text(proc.stdout)
r={'module':module,'command':cmd,'cwd':str(root),'started_at':start.isoformat(),'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':proc.returncode,'source_sha256':before,'source_sha256_after':hashof(source),'source_snapshot':str(snap),'source_snapshot_sha256':hashof(snap),'log_path':str(log),'log_sha256':hashof(log),'environment':str(cp),'environment_sha256':hashof(cp)}
if proc.returncode==0:r.update(olean_path=str(obj),olean_sha256=hashof(obj))
stem.with_suffix('.json').write_text(json.dumps(r,indent=2)+'\n')
print(module+' exit='+str(proc.returncode)+' '+str(log),flush=True)
if proc.returncode or 'warning:' in proc.stdout:print(proc.stdout[:6000],flush=True)
sys.exit(proc.returncode)
