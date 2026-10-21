#!/usr/bin/env python3
"""Official compiler only. Preserve every actual attempt and source snapshot."""
import datetime,hashlib,json,os,pathlib,re,subprocess,sys,time
root=pathlib.Path(__file__).resolve().parent.parent
config_path=root/'environment/environment.json'
if len(sys.argv)==2 and sys.argv[1] in {'NativeCrossingRegionCore','NativeCrossingRegionFinal','NativeCrossingLocal','NativeCrossingCompactExit','NativeCrossingStrict','NativeCrossingExceptional','NativeCrossingRates','NativeCrossingInvariant','NativeCrossingQMinimum','NativeCrossingExit','NativeCrossingLeaves','NativeCrossingRegionHitCore','NativeCrossingRawConsumers','AuditCrossingRegion'}:
    config_path=root/'environment/core_environment.json'
config=json.loads(config_path.read_text())
if len(sys.argv)!=2 or sys.argv[1] not in {'NativeCrossingRegionTarget','NativeCrossingFlowTools','NativeCrossingMiddleGeometry','NativeCrossingQComparison','NativeCrossingGluing','NativeCrossingLocal','NativeCrossingCompactExit','NativeCrossingStrict','NativeCrossingExceptional','NativeCrossingRates','NativeCrossingInvariant','NativeCrossingQMinimum','NativeCrossingExit','NativeCrossingLeaves','NativeCrossingRegionHitCore','NativeCrossingRawConsumers','NativeCrossingRegionGeometry','NativeCrossingLyapunov','NativeCrossingRegionCore','NativeCrossingRegionFinal','AuditCrossingRegion'}:
    raise SystemExit('Build only LEAD-006 owned modules')
module=sys.argv[1]; source=root/'source'/(module+'.lean')
if not source.is_file(): raise SystemExit('Missing actual source: '+str(source))
ids=[int(p.stem.rsplit('-',1)[1]) for p in (root/'build').glob(module+'-*.json')]
number=max(ids,default=0)+1; stem=root/'build'/(module+'-'+str(number).zfill(3))
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
snapshot=stem.with_suffix('.source.lean.txt');snapshot.write_bytes(source.read_bytes());before=hashof(source)
command=[config['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(root/'source'),str(source),'-o',str(root/'objects'/(module+'.olean'))]
env=dict(os.environ);env['LEAN_PATH']=config['LEAN_PATH']
for key in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(key,None)
start=time.time();error=None;timed_out=False
try:
    proc=subprocess.run(command,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
    output=proc.stdout;code=proc.returncode
except subprocess.TimeoutExpired as exc:
    timed_out=True;code=124;output=exc.stdout or ''
    if isinstance(output,bytes):output=output.decode('utf-8',errors='replace')
    output+='\nBUILD_TIMEOUT_240_SECONDS\n'
except OSError as exc:
    code=127;error=repr(exc);output=error+'\n'
log=stem.with_suffix('.log');log.write_text(output)
receipt={'module':module,'command':command,'cwd':str(root),'started_at':datetime.datetime.fromtimestamp(start,datetime.timezone.utc).isoformat(),'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':code,'timed_out':timed_out,'source_sha256':before,'source_sha256_after':hashof(source),'source_snapshot':str(snapshot),'source_snapshot_sha256':hashof(snapshot),'log_path':str(log),'log_sha256':hashof(log),'environment':str(config_path),'environment_sha256':hashof(config_path),'error':error}
if code==0:
    obj=pathlib.Path(command[-1]);receipt.update({'olean_path':str(obj),'olean_sha256':hashof(obj)})
stem.with_suffix('.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(output,end='');print('exit_code='+str(code)+' receipt='+str(stem.with_suffix('.json')))
sys.exit(code)
