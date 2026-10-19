#!/usr/bin/env python3
"""Build only missing verbatim native references needed by this cap proof."""
import hashlib,json,os,re,subprocess,time
from pathlib import Path
W=Path(__file__).resolve().parent
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
R=L/'stable435/differential-geometry'; old=R/'.lake/build/lib/lean'
lean=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
D=W/'reference-build'/('run-'+str(time.time_ns())); O=D/'objects';O.mkdir(parents=True)
links=[]
for f in sorted((old/'DifferentialGeometry').rglob('*')):
    if not f.is_file():continue
    dest=O/f.relative_to(old);dest.parent.mkdir(parents=True,exist_ok=True)
    dest.symlink_to(f)
    links.append({'path':str(dest),'target':str(f),'sha256':hashlib.sha256(f.read_bytes()).hexdigest()})
(D/'readonly-overlay.json').write_text(json.dumps(links,indent=2)+'\n')
paths=[L/'stable435/formal/.lake/build/lib/lean',old]
paths+=sorted((L/'stable435/formal/.lake/packages').glob('*/.lake/build/lib/lean'))
seen=set();order=[]
def scan(m):
    if m in seen:return
    seen.add(m)
    if any((p/(m.replace('.','/')+'.olean')).is_file() for p in paths):return
    src=R/(m.replace('.','/')+'.lean')
    if not src.is_file():raise RuntimeError('missing source '+m)
    for dep in re.findall(r'^\s*(?:public |private )?import\s+([A-Za-z0-9_.]+)',src.read_text(),re.M):scan(dep)
    order.append((m,src))
for m in ['DifferentialGeometry.Topology.LocalDegree.Product','DifferentialGeometry.Topology.ClosedBall.NullhomotopyExtension']:scan(m)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=':'.join(map(str,[O,*paths]))
(D/'environment.json').write_text(json.dumps({'lean':str(lean),'LEAN_PATH':env['LEAN_PATH'],'scope':'only missing 8 verbatim native references, no old rebuild/edits'},indent=2)+'\n')
runs=[]
for m,src in order:
    obj=O/(m.replace('.','/')+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
    cmd=[str(lean),'-DmaxHeartbeats=8000000','--root='+str(R),str(src),'-o',str(obj)]
    log=D/(m+'.log')
    started=time.time()
    p=subprocess.run(cmd,cwd=R,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log.write_text(p.stdout)
    r={'module':m,'source':str(src),'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'command':cmd,'exit_code':p.returncode,'duration':time.time()-started,'log':str(log),'object':str(obj),'object_sha256':hashlib.sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None}
    runs.append(r);(D/'runs.json').write_text(json.dumps(runs,indent=2)+'\n')
    print(m,p.returncode,flush=True)
    if p.returncode:print(p.stdout,flush=True);raise SystemExit(p.returncode)
(D/'result.json').write_text(json.dumps({'pass':True,'objects':str(O),'fresh_verbatim_references':len(runs)},indent=2)+'\n')
print(json.dumps({'objects':str(O),'sources':len(runs)}),flush=True)
