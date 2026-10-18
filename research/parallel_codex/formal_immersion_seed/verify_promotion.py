from pathlib import Path
import datetime,hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent
ROOT=W.parents[2];EV=W/'integration';OBJ=EV/'fresh-objects'
assert not OBJ.exists();OBJ.mkdir()
C=json.loads((W/'environment.json').read_text());P=json.loads((EV/'promotion.json').read_text())
FORMAL=ROOT/'stable435/formal';TOOL=C['tool']
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=':'.join([str(OBJ)]+[p for p in C['LEAN_PATH'].split(':')[1:] if '/research/' not in p])
assert str(W/'objects') not in env['LEAN_PATH']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2)+'\n')
save('environment.json',dict(tool=TOOL,cwd=str(FORMAL),LEAN_PATH=env['LEAN_PATH'],scope='Fresh all4 promoted sources, unchanged reference atlas, and main umbrella; old canonical/native/reference caches reused. No research module fallback.'))
old=json.loads((EV/'old-canonical-hashes.json').read_text())
tracked={str(ROOT/p):h for p,h in old.items()}
# Lean selects an import root by its first namespace component. Populate old
# Poincare4D modules in the overlay so the new shared prefix cannot shadow them.
reused=[]
for s in old:
 f=(ROOT/s).relative_to(FORMAL).with_suffix('.olean')
 p=FORMAL/'.lake/build/lib/lean'/f
 assert p.is_file(),str(p)
 q=OBJ/f;q.parent.mkdir(parents=True,exist_ok=True)
 artifacts=sorted(set([p]+list(p.parent.glob(p.name+'.*'))+
   list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))))
 for a in artifacts:(q.parent/a.name).symlink_to(a.resolve())
 reused.append(dict(module=str(f),object=str(p.resolve()),sha256=sha(p)))
save('old-canonical-cache-reuse.json',reused)
for x in P['sources']:
 for key in ['original','promoted']:
  p=ROOT/x[key];assert sha(p)==x[key+'_sha256'];tracked[str(p)]=sha(p)
tracked[str(FORMAL/'Poincare4D.lean')]=P['umbrella_sha256']
mods={x['module']:ROOT/x['promoted'] for x in P['sources']}
seen=set();order=[]
def visit(m):
 if m in seen:return
 seen.add(m)
 for dep in re.findall(r'^import ([A-Za-z0-9_.]+)$',mods[m].read_text(),re.M):
  if dep in mods:visit(dep)
 order.append(m)
for m in mods:visit(m)
runs=[]
def run(stage,p,out=None):
 cmd=[TOOL,'-DmaxHeartbeats=4000000','--root='+str(FORMAL if out else EV),str(p)]
 if out:out.parent.mkdir(parents=True,exist_ok=True);cmd+=['-o',str(out)]
 t=time.monotonic();r=subprocess.run(cmd,cwd=FORMAL,env=env,capture_output=True,text=True)
 log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
 v=dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-t)
 runs.append(v);save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
 if r.returncode or (out and log):print(log,flush=True);raise SystemExit(1)
 return log
# Build the one newly needed unchanged reference module, keeping all other reference branches available.
REF=ROOT/'stable435/differential-geometry'
refmod='DifferentialGeometry.Topology.Manifold.CoveringAtlas'
refsrc=REF/'DifferentialGeometry/Topology/Manifold/CoveringAtlas.lean'
tracked[str(refsrc)]=sha(refsrc)
def overlay(src,dst,route):
 dst.mkdir(exist_ok=True)
 for child in src.iterdir():
  q=dst/child.name
  if route and child.name==route[0]:overlay(child,q,route[1:])
  elif child.name.startswith('CoveringAtlas.') and not route:continue
  else:q.symlink_to(child.resolve(),target_is_directory=child.is_dir())
overlay(REF/'.lake/build/lib/lean/DifferentialGeometry',OBJ/'DifferentialGeometry',['Topology','Manifold'])
# run() has the formal source root for canonical files; reference uses its own root.
cmd=[TOOL,'-DmaxHeartbeats=4000000','--root='+str(REF),str(refsrc),'-o',str(OBJ/Path(*refmod.split('.')).with_suffix('.olean'))]
r=subprocess.run(cmd,cwd=FORMAL,env=env,capture_output=True,text=True);log=r.stdout+r.stderr
(EV/'CoveringAtlas.log').write_text(log);runs.append(dict(stage='CoveringAtlas',command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode())))
assert r.returncode==0 and not log,log
print('CoveringAtlas',r.returncode,len(log.encode()),flush=True)
for m in order:run(m.rsplit('.',1)[-1],mods[m],OBJ/Path(*m.split('.')).with_suffix('.olean'))
run('Poincare4D',FORMAL/'Poincare4D.lean',OBJ/'Poincare4D.olean')
p=EV/'AllCanonicalDeclarations.lean'
p.write_text('''import Poincare4D
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m.toString.startsWith "Poincare4D." then
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do
          throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
''')
log=run('all-canonical-declarations',p)
decl=[];loaded={};axs=set()
for l in log.splitlines():
 if l.startswith('LOAD\t'):
  _,m,path=l.split('\t');loaded[m]=path
  if m in mods or m=='Poincare4D' or m=='DifferentialGeometry.Topology.Manifold.CoveringAtlas':assert Path(path)==OBJ/Path(*m.split('.')).with_suffix('.olean')
 if l.startswith('DECL\t'):
  _,m,n,i,pr,a=l.split('\t');aa=[x.strip() for x in a.strip('[]').split(',') if x.strip()];axs.update(aa)
  decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=aa))
assert set(mods)<=set(loaded)
save('actual-loader.json',loaded);save('compiled-declarations.json',decl)
unchanged=all(sha(Path(p))==h for p,h in tracked.items())
save('tracked-source-hashes.json',tracked)
new=[d for d in decl if d['module'] in mods]
v=dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),fresh_sources=6,promoted_sources=4,canonical_modules=P['new_canonical_count'],all_canonical_constants=len(decl),new_constants=len(new),new_public_constants=sum(not(d['private'] or d['internal']) for d in new),axioms=sorted(axs),sources_unchanged=unchanged,actual_loader_modules=len(loaded),toolchain=subprocess.check_output([TOOL,'--version'],text=True).strip(),scope='All4 complete promoted sources plus unchanged reference CoveringAtlas and umbrella fresh; every compiled canonical declaration audited including private/generated; old native/reference/canonical prerequisites reused, no full old-library rebuild',runs=runs)
v['pass']=unchanged and all(r['exit_code']==0 for r in runs) and bool(decl)
save('verification.json',v);print('FINAL',v['pass'],'all',len(decl),'new',len(new),flush=True)
raise SystemExit(0 if v['pass'] else 1)
