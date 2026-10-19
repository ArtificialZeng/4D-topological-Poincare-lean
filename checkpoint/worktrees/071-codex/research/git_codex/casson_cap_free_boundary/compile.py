#!/usr/bin/env python3
"""Scoped development compiler; old dependency prefixes are read-only."""
import hashlib,json,os,subprocess,sys,time
from pathlib import Path
W=Path(__file__).resolve().parent
R=W.parents[2]
legacy=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
lean=legacy/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
paths=[legacy/'stable435/formal/.lake/build/lib/lean',legacy/'stable435/differential-geometry/.lake/build/lib/lean']
paths += sorted((legacy/'stable435/formal/.lake/packages').glob('*/.lake/build/lib/lean'))
name=sys.argv[1] if len(sys.argv)>1 else 'CapFreeBoundary'
for p in sorted((W/'reference-build').glob('run-*/result.json'),reverse=True):
 if json.loads(p.read_text()).get('pass'):
  paths.insert(0,Path(json.loads(p.read_text())['objects']));break
own_deps={}
for p in sorted((W/'development').glob('run-*/result.json'),reverse=True):
 try:
  r=json.loads(p.read_text()); e=json.loads((p.parent/'environment.json').read_text())
  src=Path(e['source']); module=src.stem
  if r['exit_code']==0 and module!=name and module not in own_deps and src.is_file() and hashlib.sha256(src.read_bytes()).hexdigest()==e['source_sha256']:
   own_deps[module]=p.parent/'objects'
 except (KeyError,OSError,ValueError):pass
paths=list(own_deps.values())+paths
logdir=W/'development'/('run-'+str(time.time_ns()))
obj=logdir/'objects';obj.mkdir(parents=True)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=':'.join(map(str,[obj,*paths]))
source=W/(name+'.lean')
cmd=[str(lean),'-DmaxHeartbeats=8000000','--root='+str(W),str(source),'-o',str(obj/(name+'.olean'))]
if os.environ.get('CAP_PROFILE')=='1':cmd.insert(1,'-Dprofiler=true')
(logdir/'environment.json').write_text(json.dumps({'tool':str(lean),'LEAN_PATH':env['LEAN_PATH'],'source':str(source),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'scope':'development fresh own1, exact old native canonical/reference dependencies; not formal author/peer pass'},indent=2)+'\n')
with (logdir/'compile.txt').open('w') as out:
 p=subprocess.run(cmd,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,text=True)
p.stdout=(logdir/'compile.txt').read_text()
(logdir/'result.json').write_text(json.dumps({'exit_code':p.returncode,'command':cmd,'log':str(logdir/'compile.txt')},indent=2)+'\n')
print(p.stdout);print(json.dumps({'exit_code':p.returncode,'logdir':str(logdir)},indent=2));sys.exit(p.returncode)
