from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent; ROOT=W.parents[3]
assert ROOT.name=='g-p-6ad1415d97d4819196422fe58fd19182',ROOT
PAIR=ROOT/'research/parallel_codex/edwards_kirby_derived_handle_pair/evidence'
cfgpath=W/'input-environment.json';cfg=json.loads(cfgpath.read_text())
TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd']);OBJ=W/'objects';OBJ.mkdir(exist_ok=False)
base=[Path(p) for p in cfg['LEAN_PATH'].split(':') if '/research/' not in p or Path(p)==PAIR/'objects' or Path(p)==W.parent/'reference-build/objects']
assert all('development' not in str(p) for p in base)
search=[Path(p) for p in cfg['source_search_paths'] if '/research/' not in p]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,v:(W/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
def imports(p):
 out=[];pre=False
 for line in parser.without_comments(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':pre=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out.extend(m[1].split())
 if not pre and 'Init' not in out:out.insert(0,'Init')
 return out
seeds=['DifferentialGeometry.Topology.PiecewiseLinear.StarSubdivision','DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCells','DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition','DifferentialGeometry.Topology.PiecewiseLinear.SimplexComplex','DifferentialGeometry.Topology.PiecewiseLinear.SimplexBall','DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary','DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance','DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubdivision','DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary']
sources={};order=[]
def resolve(n):
 if n in sources:return
 f=Path(*n.split('.')).with_suffix('.lean');p=next((d/f for d in search if(d/f).is_file()),None)
 assert p,('missing source',n);sources[n]=p.resolve()
 for d in imports(p):resolve(d)
 order.append(n)
for n in seeds:resolve(n)
old={};missing=[];tracked=set(sources.values());reused={}
pairloader=json.loads((PAIR/'actual-loader.json').read_text());pairhash=json.loads((PAIR/'hashes-before.json').read_text())
for n in order:
 f=Path(*n.split('.')).with_suffix('.olean');p=next((d/f for d in base if(d/f).is_file()),None)
 if p is None:missing.append(n);continue
 p=p.resolve();old[n]=p
 artifacts=sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))+list(p.parent.glob(p.stem+'.trace'))))
 tracked.update(a.resolve() for a in artifacts)
 accepted=n in pairloader and pairloader[n]['sha256']==sha(p) and pairhash.get(str(sources[n].relative_to(ROOT)))==sha(sources[n])
 reused[n]=dict(source=str(sources[n]),source_sha256=sha(sources[n]),object=str(p),object_sha256=sha(p),artifacts={str(a):sha(a) for a in artifacts},exact_pair_evidence_source_object_match=accepted,provenance='accepted pair20 reference/native cache read-only' if accepted else 'additional existing native cache pinned read-only; not claimed pair20 prior verification')
 if n.startswith('DifferentialGeometry.'):
  q=OBJ/f;q.parent.mkdir(parents=True,exist_ok=True)
  for a in artifacts:
   target=q.parent/a.name
   if not target.exists():target.symlink_to(a)
assert all(n.startswith('DifferentialGeometry.') for n in missing),missing
save('closure.json',dict(seeds=seeds,full_source_closure_count=len(order),sources={n:str(sources[n]) for n in order},imports={n:imports(sources[n]) for n in order},topological_order=order,missing_reference_modules=missing))
save('cache-reuse.json',reused)
save('fresh-reference-list.json',[dict(module=n,source=str(sources[n]),source_sha256=sha(sources[n]),output=str(OBJ/Path(*n.split('.')).with_suffix('.olean'))) for n in missing])
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E.pop('LEAN_SRC_PATH',None);E['LEAN_PATH']=':'.join([str(OBJ),*map(str,base)])
environment=dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=E['LEAN_PATH'],source_search_paths=list(map(str,search)),fresh_reference_modules=missing,root_target='AmbientCellSelection',root_target_objects_excluded=True,scope='Only missing exact reference whole sources are compiled; prior pair20/native caches reused read-only. No root target compilation or source modification.')
save('environment.json',environment)
for d in [CWD,ROOT/'stable435/differential-geometry']+[p for p in (CWD/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if(d/n).is_file():tracked.add((d/n).resolve())
tracked.update([TOOL,Path(__file__).resolve(),cfgpath,PAIR/'environment.json',PAIR/'verification.json',PAIR/'actual-loader.json',PAIR/'hashes-before.json',ROOT/'research/build435stable/verify-current.py',W/'environment.json',W/'closure.json',W/'cache-reuse.json',W/'fresh-reference-list.json'])
hashes=lambda:{str(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before)
runs=[]
def run(stage,p,out=None):
 sr=W if p.parent==W else next(d for d in search if p.is_relative_to(d))
 cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(sr),str(p)]+(['-o',str(out)] if out else [])
 t=time.monotonic();r=subprocess.run(cmd,cwd=CWD,env=E,capture_output=True,text=True);log=r.stdout+r.stderr;(W/(stage+'.log')).write_text(log)
 item=dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warning_count=log.count('warning:'),seconds=time.monotonic()-t)
 if out:item.update(output=str(out),object_sha256=sha(out) if out.exists() else None)
 runs.append(item);save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
 if r.returncode!=0:save('failure.json',item);print(log,flush=True);sys.exit(r.returncode)
 return log
print('REFERENCE PLAN',len(order),'headers;',len(missing),'fresh',missing,flush=True)
for n in missing:
 out=OBJ/Path(*n.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True);assert not out.exists() and not out.is_symlink()
 run('compile-'+n,sources[n],out)
loader='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
owned='#['+', '.join('`'+n for n in missing)+']'
probe=W/'ReferenceProbe.lean';probe.write_text(''.join('import '+n+'\n' for n in seeds)+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if '''+owned+'''.contains env.header.moduleNames[i.toNat]! then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial then throwError "Unsafe axiom/implementation {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\\t{env.header.moduleNames[i.toNat]!}\\t{n}\\t{axs.toList}"
''')
tracked.add(probe);before[str(probe)]=sha(probe);save('hashes-before.json',before)
log=run('reference-probe',probe);loaded={};decl=[]
for line in log.splitlines():
 v=line.split('\t')
 if v[0]=='LOAD':
  _,n,pp=v;actual=Path(pp);assert actual.is_file();expected=OBJ/Path(*n.split('.')).with_suffix('.olean') if n in missing else old[n];assert actual.resolve()==expected.resolve(),(n,actual,expected)
  loaded[n]=dict(selected_path=pp,resolved_path=str(actual.resolve()),sha256=sha(actual))
 if v[0]=='DECL':decl.append(dict(module=v[1],name=v[2],axioms=v[3]))
assert set(loaded)==set(order),(len(loaded),len(order),set(order)-set(loaded))
after=hashes();save('hashes-after.json',after);assert before==after
save('actual-loader.json',loaded);save('compiled-declarations.json',decl)
v=dict(pass_=True,recorded_utc=datetime.now(timezone.utc).isoformat(),fresh_reference_count=len(missing),fresh_reference_modules=missing,whole_reference_source_builds_zero_diagnostics=all(r['diagnostic_bytes']==0 for r in runs if r['stage'].startswith('compile-')),fresh_all_compiled_count=len(decl),fresh_all_compiled_axioms_standard3=True,actual_loader_count=len(loaded),tracked_hash_count=len(before),source_and_cache_hashes_unchanged=True,prior_pair_exact_match_count=sum(x['exact_pair_evidence_source_object_match'] for x in reused.values()),additional_native_cache_count=sum(not x['exact_pair_evidence_source_object_match'] for x in reused.values()),target_compiled=False,target_objects_reused=False,source_modified=False,environment=str(W/'environment.json'))
v['pass']=v.pop('pass_');save('verification.json',v);print('REFERENCE BUILD PASS',json.dumps(v),flush=True)
