#!/usr/bin/env python3
"""Compile ONE read-only DG dependency source (copied byte-identically into dependency_sources/) into the scope's
namespace view dg-objects/. Official compiler only; every attempt keeps its receipt, log and source snapshot."""
import datetime,hashlib,json,os,pathlib,subprocess,sys,time
root=pathlib.Path(__file__).resolve().parent.parent
config_path=root/'environment/environment.json'
config=json.loads(config_path.read_text())
view=json.loads((root/'environment/dg-view.json').read_text())
if len(sys.argv)!=2 or sys.argv[1] not in view['dg_source_pins']:
    raise SystemExit('Build only pinned DG dependency modules')
module=sys.argv[1]; rel=module.replace('.','/')
source=root/'dependency_sources'/(rel+'.lean')
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
if hashof(source)!=view['dg_source_pins'][module]['sha256']: raise SystemExit('source differs from pinned DG source')
tag=module.replace('.','__')
ids=[int(p.stem.rsplit('-',1)[1]) for p in (root/'build').glob(tag+'-*.json')]
stem=root/'build'/(tag+'-'+str(max(ids,default=0)+1).zfill(3))
snapshot=stem.with_suffix('.source.lean.txt');snapshot.write_bytes(source.read_bytes())
out=root/'dg-objects'/(rel+'.olean'); out.parent.mkdir(parents=True,exist_ok=True)
if out.is_symlink(): out.unlink()
command=[config['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(root/'dependency_sources'),str(source),'-o',str(out)]
env=dict(os.environ);env['LEAN_PATH']=config['LEAN_PATH']
for key in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(key,None)
start=time.time();timed_out=False
try:
    proc=subprocess.run(command,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=280)
    output=proc.stdout;code=proc.returncode
except subprocess.TimeoutExpired as exc:
    timed_out=True;code=124;output=(exc.stdout or b'').decode('utf-8','replace') if isinstance(exc.stdout,bytes) else (exc.stdout or '')
    output+='\nBUILD_TIMEOUT_280_SECONDS\n'
log=stem.with_suffix('.log');log.write_text(output)
receipt={'module':module,'command':command,'started_at':datetime.datetime.fromtimestamp(start,datetime.timezone.utc).isoformat(),'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':code,'timed_out':timed_out,'source_sha256':hashof(source),'pinned_original':view['dg_source_pins'][module]['source'],'source_snapshot_sha256':hashof(snapshot),'log_sha256':hashof(log),'environment_sha256':hashof(config_path)}
if code==0: receipt['olean_sha256']=hashof(out)
stem.with_suffix('.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(output,end='');print('exit_code='+str(code)+' receipt='+str(stem.with_suffix('.json')));sys.exit(code)
