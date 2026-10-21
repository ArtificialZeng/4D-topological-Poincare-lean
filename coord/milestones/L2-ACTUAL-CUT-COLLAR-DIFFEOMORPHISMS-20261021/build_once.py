from pathlib import Path
import datetime,hashlib,json,os,subprocess,sys,time
base=Path(__file__).resolve().parent
cfg=json.loads((base/'environment.json').read_text())
repo=base.parents[2]
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
env=dict(os.environ,LEAN_PATH=cfg['LEAN_PATH'])
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
results=[]
for mod in cfg['compile_order']:
 src=base/'AuditCutCollarDiffeomorphMilestone.lean' if mod=='AuditCutCollarDiffeomorphMilestone' else repo/cfg['modules'][mod]['source']
 receipt=base/'build'/(mod+'-integration-001.json'); log=receipt.with_suffix('.log')
 assert not receipt.exists(), 'One integration pass only; diagnose an actual failure before retry'
 before=digest(src)
 if mod in cfg['modules']:assert before==cfg['modules'][mod]['source_sha256']
 cmd=[cfg['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(src.parent),str(src),'-o',str(base/'objects'/(mod+'.olean'))]
 start=time.monotonic();peak=0;fault=None
 print('START '+mod,flush=True)
 with log.open('w') as out:
  proc=subprocess.Popen(cmd,cwd=src.parent,env=env,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
  (base/'CURRENT.json').write_text(json.dumps({'module':mod,'pid':proc.pid,'source':str(src),'started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()})+'\n')
  while proc.poll() is None:
   probe=subprocess.run(['ps','-p',str(proc.pid),'-o','rss='],capture_output=True,text=True)
   try:peak=max(peak,int(probe.stdout.strip() or 0))
   except ValueError:pass
   if time.monotonic()-start>cfg['timeout_seconds'] or peak>cfg['rss_limit_kib']:
    fault='OWN_BUILD_TIMEOUT_OR_RSS_GUARD';proc.terminate()
    try:proc.wait(5)
    except subprocess.TimeoutExpired:proc.kill();proc.wait()
    break
   time.sleep(.2)
  rc=proc.wait()
 data={'module':mod,'command':cmd,'cwd':str(src.parent),'source_sha256':before,'source_sha256_after':digest(src),'exit_code':rc,'elapsed_seconds':round(time.monotonic()-start,3),'peak_rss_kib':peak,'runtime_fault':fault,'log_path':str(log),'log_sha256':digest(log),'fresh_integration_objects':str(base/'objects'),'baseline_objects_reused':True,'full_clean_build':False,'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat()}
 receipt.write_text(json.dumps(data,indent=2)+'\n');results.append(data)
 (base/'BUILD_SUMMARY.json').write_text(json.dumps({'status':'IN_PROGRESS' if rc==0 else 'FAILED','records':results},indent=2)+'\n')
 print(json.dumps({'module':mod,'exit_code':rc,'seconds':data['elapsed_seconds'],'peak_GiB':round(peak/1024/1024,2),'runtime_fault':fault}),flush=True)
 if rc or before!=data['source_sha256_after'] or 'sorry' in log.read_text().lower():
  print(log.read_text()[-2500:],flush=True);sys.exit(1)
(base/'BUILD_SUMMARY.json').write_text(json.dumps({'status':'PASS','records':results,'original_theorem_complete':False},indent=2)+'\n')
print('SCOPED_FULL_CUT_COLLAR_INTEGRATION_PASS',flush=True)
