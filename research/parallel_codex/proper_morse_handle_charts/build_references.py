from pathlib import Path
import json,os,subprocess,time,hashlib
W=Path(__file__).resolve().parent;ROOT=W.parents[2];plan=json.loads((W/'reference-build-plan.json').read_text());cfg=json.loads((W.with_name('proper_vertical_morse')/'environment.json').read_text());obj=W/'reference-objects';obj.mkdir(exist_ok=True);logs=W/'reference-logs';logs.mkdir(exist_ok=True)
base=[p for p in cfg['LEAN_PATH'].split(os.pathsep) if 'proper_vertical_morse/objects' not in p]
# Lean resolves a hierarchical package at its first namespace root. Materialize
# directories with read-only symlinked existing artifacts, so new modules cannot
# hide the remainder of a selected package. Never follow a writable directory link.
linked=0
for prefix in base:
 for ns in ['Mathlib','DifferentialGeometry','Poincare4D']:
  top=Path(prefix)/ns
  if not top.is_dir():continue
  for parent,dirs,files in os.walk(top,followlinks=True):
   dst=obj/ns/Path(parent).relative_to(top);dst.mkdir(parents=True,exist_ok=True)
   for file in files:
    if not ('.olean' in file or '.ir' in file):continue
    target=dst/file
    if not target.exists():target.symlink_to((Path(parent)/file).resolve());linked+=1
print('read-only inherited artifact links',linked,flush=True)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=os.pathsep.join([str(obj)]+base);sources=[W/'ported',ROOT/'research/manifold_arc_realization/compat']+list(map(Path,cfg['source_search_paths']));runs=[]
for n in plan['missing_order']:
 p=Path(plan['sources'][n]);out=obj/Path(*n.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
 if out.exists():continue
 roots=[s for s in sources if p.is_relative_to(s) and p.relative_to(s)==Path(*n.split('.')).with_suffix('.lean')];assert roots,(n,p)
 cmd=[cfg['tool'],'-DmaxHeartbeats=4000000','--root='+str(roots[0]),str(p),'-o',str(out)];t=time.monotonic();r=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(logs/(n+'.log')).write_text(log);runs.append({'module':n,'source':str(p),'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(log.encode()),'seconds':round(time.monotonic()-t,3)});(W/'reference-build-runs.json').write_text(json.dumps(runs,indent=2)+'\n');print(n,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
else:
 print('REFERENCE BUILD COMPLETE',flush=True)
(W/'reference-environment.json').write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH'],'tool':cfg['tool'],'source_search_paths':[str(W),str(W/'ported'),str(ROOT/'research/manifold_arc_realization/compat')]+cfg['source_search_paths'][1:]},indent=2)+'\n')
raise SystemExit(r.returncode if runs else 0)
