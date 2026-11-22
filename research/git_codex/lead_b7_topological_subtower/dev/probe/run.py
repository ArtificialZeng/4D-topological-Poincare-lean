#!/usr/bin/env python3
# No-receipt probe (not evidence). Same lean, same LEAN_PATH (probe objects first). Watchdog 240 s / 8 GiB.
# usage: python3 dev/probe/run.py dev/probe/X.lean [X.olean]   -- every run is archived under dev/probe/runs/
import json,os,subprocess,sys,time,shutil,pathlib
P=pathlib.Path(__file__).resolve().parent; ROOT=P.parent.parent
e=json.load(open(ROOT/'environment/environment.json'))
src=pathlib.Path(sys.argv[1]).resolve(); out=sys.argv[2] if len(sys.argv)>2 else None
imports_probe=src.name=='B7TopologicalImports.lean'
n=len(list((P/'runs').iterdir())); tag='%03d-%s'%(n+1,src.stem)
d=P/'runs'/tag; d.mkdir(); shutil.copy(src,d/(src.name+'.txt'))
cmd=[e['lean'],'-DautoImplicit=false','-DmaxHeartbeats='+str(e['max_heartbeats']),'--root='+str(P),str(src)]
if out: cmd+=['-o',str(P/'objs'/out)]
if imports_probe:
    parent_paths=[]
    for module in ('B7AReduce','Nov18SmoothStageClosed'):
        path=e['supplier_bindings'][module]['environment']['path']
        parent_paths.extend(json.loads(pathlib.Path(path).read_bytes())['LEAN_PATH'].split(':'))
    lean_path=':'.join(dict.fromkeys(parent_paths))
else:
    lean_path=str(P/'objs')+':'+e['LEAN_PATH']
env=dict(os.environ); env['LEAN_PATH']=lean_path
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']: env.pop(k,None)
t=time.time(); peak=0; killed=None
with open(d/'log.txt','w') as f:
    p=subprocess.Popen(cmd,cwd=str(P),env=env,stdout=f,stderr=subprocess.STDOUT)
    while p.poll() is None:
        try: rss=int(subprocess.run([str(ROOT/'dev/watchdog/ps'),'-o','rss=','-p',str(p.pid)],capture_output=True,text=True).stdout.strip() or 0)
        except Exception: rss=0
        peak=max(peak,rss)
        if rss>e['max_rss_gb']*1048576: killed='RSS'; p.kill(); break
        if time.time()-t>e['max_seconds']: killed='TIME'; p.kill(); break
        if peak==0 and time.time()-t>2: killed='RSS_UNAVAILABLE'; p.kill(); break
        time.sleep(0.5)
    code=p.wait()
if peak==0 and not killed:
    killed='RSS_UNAVAILABLE'
with open(d/'log.txt','a') as f: f.write('\nexit=%s killed=%s peak_rss_kb=%d secs=%.0f run=%s\n'%(code,killed,peak,time.time()-t,tag))
print(open(d/'log.txt').read()[-6000:])
sys.exit(0 if code==0 and not killed else 1)
