#!/usr/bin/env python3
"""Official compiler only. Preserve every actual attempt and source snapshot."""
import datetime,hashlib,json,os,pathlib,re,subprocess,sys,time,resource
root=pathlib.Path(__file__).resolve().parent.parent
config_path=root/'environment/environment.json'
config=json.loads(config_path.read_text())
if len(sys.argv)!=2 or sys.argv[1] not in json.loads((root/'environment/missing_named_supplier_closure.json').read_text())['compile_order']:
    raise SystemExit('Build only actual regular level orientation owned modules')
module=sys.argv[1]; source=pathlib.Path(json.loads((root/'environment/missing_named_supplier_closure.json').read_text())['reference_root'])/(module.replace('.','/')+'.lean'); label=module.rsplit('.',1)[1]
if not source.is_file(): raise SystemExit('Missing actual source: '+str(source))
ids=[int(p.stem.rsplit('-',1)[1]) for p in (root/'build').glob(label+'-*.json')]
number=max(ids,default=0)+1; stem=root/'build'/(label+'-'+str(number).zfill(3))
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
snapshot=stem.with_suffix('.source.lean.txt');snapshot.write_bytes(source.read_bytes());before=hashof(source)
command=[config['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(pathlib.Path(json.loads((root/'environment/missing_named_supplier_closure.json').read_text())['reference_root'])),str(source),'-o',str(root/'objects'/(module.replace('.','/')+'.olean'))]
pathlib.Path(command[-1]).parent.mkdir(parents=True,exist_ok=True)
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
peak_rss_bytes=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
rss_bound_bytes=6*1024**3
rss_bound_verified=peak_rss_bytes<=rss_bound_bytes
if not rss_bound_verified:
    code=137;output+='\nPOST_EXIT_RSS_BOUND_EXCEEDED\n'
log=stem.with_suffix('.log');log.write_text(output)
receipt={'module':module,'command':command,'cwd':str(root),'started_at':datetime.datetime.fromtimestamp(start,datetime.timezone.utc).isoformat(),'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':code,'timed_out':timed_out,'source_sha256':before,'source_sha256_after':hashof(source),'source_snapshot':str(snapshot),'source_snapshot_sha256':hashof(snapshot),'log_path':str(log),'log_sha256':hashof(log),'environment':str(config_path),'environment_sha256':hashof(config_path),'error':error,'peak_rss_bytes':peak_rss_bytes,'rss_bound_bytes':rss_bound_bytes,'rss_bound_verified':rss_bound_verified,'rss_measurement':'Darwin getrusage(RUSAGE_CHILDREN) after bounded build','live_rss_cap_enforced':False,'live_rss_cap_limitation':'sandbox denies ps and resource limit changes','timeout_seconds':240}
if code==0:
    obj=pathlib.Path(command[-1]);receipt.update({'olean_path':str(obj),'olean_sha256':hashof(obj)})
stem.with_suffix('.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(output,end='');print('exit_code='+str(code)+' receipt='+str(stem.with_suffix('.json')))
sys.exit(code)
