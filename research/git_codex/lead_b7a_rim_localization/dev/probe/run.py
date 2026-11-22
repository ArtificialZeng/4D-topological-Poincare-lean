#!/usr/bin/env python3
# No-receipt probe (not evidence). Same lean, same LEAN_PATH (probe objects first). Watchdog 240 s / 8 GiB.
# usage: python3 dev/probe/run.py dev/probe/X.lean [X.olean]   -- every run is archived under dev/probe/runs/
import json,os,subprocess,sys,time,shutil,pathlib
P=pathlib.Path(__file__).resolve().parent; ROOT=P.parent.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT/'environment'))
from darwin_rss import current_rss_kib, peak_child_rss_kib
e=json.load(open(ROOT/'environment/environment.json'))
src=pathlib.Path(sys.argv[1]).resolve(); out=sys.argv[2] if len(sys.argv)>2 else None
n=len(list((P/'runs').iterdir())); tag='%03d-%s'%(n+1,src.stem)
d=P/'runs'/tag; d.mkdir(); shutil.copy(src,d/(src.name+'.txt'))
cmd=[e['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000',str(src)]
if out: cmd+=['-o',str(P/'objs'/out)]
env=dict(os.environ); env['LEAN_PATH']=str(P/'objs')+':'+e['LEAN_PATH']
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']: env.pop(k,None)
t=time.time(); peak=0; killed=None
with open(d/'log.txt','w') as f:
    p=subprocess.Popen(cmd,cwd=str(P),env=env,stdout=f,stderr=subprocess.STDOUT)
    while p.poll() is None:
        rss=current_rss_kib(p.pid)
        peak=max(peak,rss)
        if rss>8*1048576: killed='RSS'; p.terminate(); break
        if time.time()-t>240: killed='TIME'; p.terminate(); break
        time.sleep(0.5)
    code=p.wait()
peak=max(peak,peak_child_rss_kib())
if killed is None and peak>8*1048576: killed='RSS'
with open(d/'log.txt','a') as f: f.write('\nexit=%s killed=%s peak_rss_kb=%d secs=%.0f run=%s\n'%(code,killed,peak,time.time()-t,tag))
print(open(d/'log.txt').read()[-6000:])
sys.exit(0 if code==0 and not killed else 1)
