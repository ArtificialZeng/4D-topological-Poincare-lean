#!/usr/bin/env python3
"""Official Lean 4.35.0 only, under a self-watchdog (RSS and time caps). Every attempt keeps a source snapshot, log and receipt."""
import datetime,hashlib,json,os,pathlib,subprocess,sys,time
root=pathlib.Path(__file__).resolve().parent.parent
config_path=root/'environment/environment.json'
config=json.loads(config_path.read_text())
allowed={'AcceptIdealHoleC','AcceptIdealHoleM','RelLevelStagesTarget','RelLevelStages','AuditRelLevelStages','IdealHolesTarget','IdealHoles','AuditIdealHoles','BranchWhTarget','BranchWh','AuditBranchWh','IdealAssemblyTarget','IdealAssembly','AuditIdealAssembly','StarLikeEmbedTarget','StarLikeEmbed','AuditStarLikeEmbed','RestrictHomeoTarget','RestrictHomeo','AuditRestrictHomeo','ConeMapTarget','ConeMap','AuditConeMap','RelLevelPairTarget','RelLevelPair','AuditRelLevelPair','QuotientChartTarget','QuotientChart','AuditQuotientChart','PieceSmallTarget','PieceSmall','AuditPieceSmall','IdealHoleConeTarget','IdealHoleCone','AuditIdealHoleCone','IdealStepThreeTarget','IdealStepThreeReduce','AuditIdealStepThreeReduce','IdealHoleE','AuditIdealHoleE','IdealHoleC','AuditIdealHoleC','IdealHoleM','AuditIdealHoleM','IdealStepThree','AuditIdealStepThree','QuotientShrinkTarget','QuotientShrink','AuditQuotientShrink'}
if len(sys.argv)!=2 or sys.argv[1] not in allowed:
    raise SystemExit('Build only: '+', '.join(sorted(allowed)))
module=sys.argv[1]; source=root/'source'/(module+'.lean')
if not source.is_file(): raise SystemExit('Missing actual source: '+str(source))
ids=[int(p.stem.rsplit('-',1)[1]) for p in (root/'build').glob(module+'-*.json')]
number=max(ids,default=0)+1; stem=root/'build'/(module+'-'+str(number).zfill(3))
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
snapshot=stem.with_suffix('.source.lean.txt');snapshot.write_bytes(source.read_bytes());before=hashof(source)
command=[config['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(root/'source'),str(source),'-o',str(root/'objects'/(module+'.olean'))]
env=dict(os.environ);env['LEAN_PATH']=config['LEAN_PATH']
for key in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(key,None)
log=stem.with_suffix('.log')
start=time.time();peak=0;killed=None
with open(log,'w') as out:
    proc=subprocess.Popen(command,cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT)
    while proc.poll() is None:
        try:
            rss=int(subprocess.run(['ps','-o','rss=','-p',str(proc.pid)],capture_output=True,text=True).stdout.strip() or 0)
        except Exception: rss=0
        peak=max(peak,rss)
        if rss>config.get('max_rss_gb',8)*1048576: killed='RSS';proc.terminate();break
        if time.time()-start>config.get('max_seconds',240): killed='TIME';proc.terminate();break
        time.sleep(0.5)
    code=proc.wait()
if killed:
    with open(log,'a') as out: out.write('\nWATCHDOG_KILL_'+killed+' (non-evidence attempt)\n')
    code=124
output=log.read_text()
receipt={'module':module,'command':command,'cwd':str(root),'started_at':datetime.datetime.fromtimestamp(start,datetime.timezone.utc).isoformat(),'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':code,'watchdog_kill':killed,'peak_rss_kb':peak,'source_sha256':before,'source_sha256_after':hashof(source),'source_snapshot':str(snapshot),'source_snapshot_sha256':hashof(snapshot),'log_path':str(log),'log_sha256':hashof(log),'environment':str(config_path),'environment_sha256':hashof(config_path)}
if code==0:
    obj=pathlib.Path(command[-1]);receipt.update({'olean_path':str(obj),'olean_sha256':hashof(obj)})
stem.with_suffix('.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(output,end='');print('exit_code='+str(code)+' peak_rss_kb='+str(peak)+' receipt='+str(stem.with_suffix('.json')))
sys.exit(code)
