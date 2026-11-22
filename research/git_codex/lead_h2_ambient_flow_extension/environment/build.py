#!/usr/bin/env python3
"""Official Lean 4.35.0 only, under a self-watchdog (RSS and time caps). Every attempt keeps a source snapshot, log and receipt."""
import datetime,hashlib,json,os,pathlib,subprocess,sys,time
root=pathlib.Path(__file__).resolve().parent.parent
config_path=root/'environment/environment.json'
config=json.loads(config_path.read_text())
import re
if len(sys.argv)!=2 or not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*', sys.argv[1]):
    raise SystemExit('One local module name required')
module=sys.argv[1]
module_path=pathlib.Path(*module.split('.'))
source=root/'source'/module_path.with_suffix('.lean')
object_path=root/'objects'/module_path.with_suffix('.olean')
object_path.parent.mkdir(parents=True, exist_ok=True)
if not source.is_file(): raise SystemExit('Missing actual source: '+str(source))
ids=[int(p.stem.rsplit('-',1)[1]) for p in (root/'build').glob(module+'-*.json')]
number=max(ids,default=0)+1
if number>config['max_official_attempts_per_module']:
    raise SystemExit('Official attempt limit reached for '+module)
stem=root/'build'/(module+'-'+str(number).zfill(3))
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
snapshot=pathlib.Path(f'{stem}.source.lean.txt');snapshot.write_bytes(source.read_bytes());before=hashof(source)
command=[config['lean'],'-DautoImplicit=false','-DmaxHeartbeats='+str(config['max_heartbeats']),'--root='+str(root/'source'),str(source),'-o',str(object_path)]
env=dict(os.environ);env['LEAN_PATH']=config['LEAN_PATH']
for key in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(key,None)
log=pathlib.Path(f'{stem}.log')
start=time.time();peak=0;killed=None
with open(log,'w') as out:
    proc=subprocess.Popen(command,cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT)
    while proc.poll() is None:
        try:
            rss=int(subprocess.run([str(root/'dev/watchdog/ps'),'-o','rss=','-p',str(proc.pid)],capture_output=True,text=True).stdout.strip() or 0)
        except Exception: rss=0
        peak=max(peak,rss)
        if rss>config['max_rss_gb']*1048576: killed='RSS';proc.kill();break
        if time.time()-start>config['max_seconds']: killed='TIME';proc.kill();break
        if peak==0 and time.time()-start>2: killed='RSS_UNAVAILABLE';proc.kill();break
        time.sleep(0.5)
    code=proc.wait()
if peak==0 and not killed:
    killed='RSS_UNAVAILABLE'
if killed:
    with open(log,'a') as out: out.write('\nWATCHDOG_KILL_'+killed+' (non-evidence attempt)\n')
    code=124
output=log.read_text()
receipt={'module':module,'command':command,'cwd':str(root),'started_at':datetime.datetime.fromtimestamp(start,datetime.timezone.utc).isoformat(),'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':code,'watchdog_kill':killed,'peak_rss_kb':peak,'source_sha256':before,'source_sha256_after':hashof(source),'source_snapshot':str(snapshot),'source_snapshot_sha256':hashof(snapshot),'log_path':str(log),'log_sha256':hashof(log),'environment':str(config_path),'environment_sha256':hashof(config_path)}
if code==0:
    obj=pathlib.Path(command[-1]);receipt.update({'olean_path':str(obj),'olean_sha256':hashof(obj)})
pathlib.Path(f'{stem}.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(output,end='');print('exit_code='+str(code)+' peak_rss_kb='+str(peak)+' receipt='+str(pathlib.Path(f'{stem}.json')))
sys.exit(code)
