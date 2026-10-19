from pathlib import Path
import json,os,subprocess,time,shutil
W=Path(__file__).resolve().parent;cfg=json.loads((W/'environment.json').read_text());prefixes=[Path(p) for p in cfg['prefixes'][1:]];U=W/'overlay';U.mkdir(exist_ok=False)
chosen=set();stats=[];families=0;suffixes=['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']
for pref in prefixes:
 added=0
 for root,dirs,files in os.walk(pref,followlinks=True):
  for f in files:
   if not f.endswith('.olean'):continue
   p=Path(root)/f;rel=p.relative_to(pref)
   if rel in chosen:continue
   chosen.add(rel);added+=1
   for suf in suffixes:
    src=p.with_suffix(suf)
    if src.is_file():
     dst=(U/rel).with_suffix(suf);dst.parent.mkdir(parents=True,exist_ok=True);dst.symlink_to(src.resolve(strict=True));families+=1
 stats.append({'prefix':str(pref),'selected_module_count':added})
(W/'overlay-build.json').write_text(json.dumps({'purpose':'single-prefix namespace resolution for actual final consumer; no hash/native audit','selection_priority':stats,'modules':len(chosen),'symlinks':families,'family_selection':'All available companion files come only from the same first-selected main provider. No cross-provider family filling.','old_libraries_modified':False},indent=2)+'\n')
shutil.copyfile(W/'Imports.lean',W/'logs/imports-01.input');shutil.copyfile(W/'environment.json',W/'logs/environment-01.json');s=(W/'Imports.lean').read_text();(W/'Imports.lean').write_text('import Mathlib.Geometry.Manifold.HasGroupoid\n'+s)
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join([str(W/'objects'),str(U)]);cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W),str(W/'Imports.lean'),'-o',str(W/'objects/Imports.olean')]
t=time.monotonic();p=subprocess.run(cmd,cwd=W,env=env,text=True,capture_output=True,timeout=600);txt=p.stdout+p.stderr;(W/'logs/imports-02.log').write_text(txt)
(W/'environment.json').write_text(json.dumps({'tool':cfg['tool'],'LEAN_PATH':env['LEAN_PATH'],'prefixes':[str(W/'objects'),str(U)],'purpose':'single actual original-puncture consumer compile support, not audit','command':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-t},indent=2)+'\n')
print('modules',len(chosen),'symlinks',families,'EXIT',p.returncode);print(txt[-6500:])
