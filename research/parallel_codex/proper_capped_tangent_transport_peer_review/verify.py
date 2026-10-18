"""Root independent source/semantic review and fresh verification of complete transport sources.
Verification code is transparently adapted from the author gate, not an independently
designed checker. Old accepted dependencies are reused read-only; all new targets and
the unchanged InvariantHyperplane reference source are freshly compiled.
"""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent; W=HERE.with_name('proper_capped_tangent_transport'); ROOT=W.parents[2]; EV=HERE/('evidence-'+datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S')); OBJ=EV/'objects'
(HERE/'LATEST_ATTEMPT').write_text(EV.name+'\n')
EV.mkdir(exist_ok=True); OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rel=lambda p:str(p.relative_to(ROOT))
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
order=json.loads((W/'source-order.json').read_text()); names=list(order)
sources=[ROOT/order[n] for n in names]; freeze=json.loads((W/'source-freeze.json').read_text())
assert {rel(p):sha(p) for p in sources}==freeze
refname='DifferentialGeometry.Analysis.ODE.InvariantHyperplane'
reffreeze=json.loads((W/'reference-freeze.json').read_text())
refsource=ROOT/next(iter(reffreeze))
assert sha(refsource)==reffreeze[rel(refsource)]
order={refname:rel(refsource),**order};names=list(order);sources=[ROOT/order[n] for n in names]
fullfreeze={**reffreeze,**freeze}
cfgfile=W/'environment.json'; cfg=json.loads(cfgfile.read_text()); TOOL=Path(cfg['tool'])
base=[Path(p) for p in cfg['LEAN_PATH'].split(os.pathsep) if Path(p).resolve() not in {(W/'objects').resolve(),(W/'reference-objects').resolve()}]
REF=EV/'reference-objects'; REF.mkdir(exist_ok=True)
assert not list(REF.iterdir())
for p in (W/'reference-objects').rglob('*'):
 if p.is_file() and p.stem!='InvariantHyperplane':
  d=REF/p.relative_to(W/'reference-objects');d.parent.mkdir(parents=True,exist_ok=True);d.symlink_to(p.resolve())
assert all(not (b/(n+'.olean')).exists() for b in base for n in names)
search=list(map(Path,cfg['source_search_paths']))
peer=W.with_name('proper_morse_slab_crossing_peer_review'); priorfile=peer/'evidence/verification.json'
prior=json.loads(priorfile.read_text()); assert prior['pass'] and (peer/'REPORT.md').exists()
old_cache=json.loads((peer/'evidence/cache-provenance.json').read_text())
old_hashes=json.loads((peer/'evidence/hashes-after.json').read_text())
old_fresh=json.loads((peer/'evidence/fresh-object-hashes.json').read_text())
spec=importlib.util.spec_from_file_location('actual_handle_parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec); spec.loader.exec_module(parser); clean=parser.without_comments
def imports(p):
 out=[]; prelude=False
 for raw in clean(p.read_text()).splitlines():
  line=raw.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out+=m[1].split()
 if not prelude and 'Init' not in out:out.insert(0,'Init')
 return out
resolved={}
def visit(n):
 if n in resolved:return
 fragment=Path(*n.split('.')).with_suffix('.lean')
 p=next((d/fragment for d in search if (d/fragment).is_file()),None)
 assert p,('missing actual source',n)
 resolved[n]=p.resolve()
 for m in imports(p):visit(m)
for n in names:visit(n)
assert all(resolved[n]==p.resolve() for n,p in zip(names,sources))
tracked=set(resolved.values()); cache={}; research={}
for n,p in sorted(resolved.items()):
 if n in names:continue
 fragment=Path(*n.split('.')).with_suffix('.olean')
 logical=next((b/fragment for b in base if (b/fragment).is_file()),None)
 assert logical,('missing actual old object',n)
 physical=logical.resolve()
 artifacts=sorted(set([physical]+list(physical.parent.glob(physical.name+'.*'))+list(physical.parent.glob(physical.stem+'.ir*'))))
 if n in old_cache:
  old=old_cache[n]
  assert old['source']==rel(p) and old['source_sha256']==sha(p)
  assert (ROOT/old['physical_path']).resolve()==physical and old['sha256']==sha(physical)
  assert all(rel(a) in old_hashes and old_hashes[rel(a)]==sha(a) for a in artifacts)
  origin='previous accepted independent full halfspace model review, reused old closure'
 elif rel(p) in prior['sources']:
  assert prior['sources'][rel(p)]==sha(p)
  assert logical.is_relative_to(peer/'evidence/objects') and old_fresh[rel(logical)]==sha(physical)
  origin='previous accepted independent fresh target object'
 else:
  raise AssertionError(('unexpected new old prerequisite',n,p,physical))
 tracked.update(artifacts)
 row=dict(source=rel(p),source_sha256=sha(p),selected_path=rel(logical),physical_path=rel(physical),sha256=sha(physical),artifacts={rel(a):sha(a) for a in artifacts},accepted_history=rel(priorfile),provenance_kind=origin)
 cache[n]=row
 if physical.is_relative_to(ROOT/'research'):research[n]=row
save('cache-provenance.json',cache);save('accepted-research-provenance.json',research)
save('resolved-header-sources.json',{n:rel(p) for n,p in sorted(resolved.items())})
public=[]; private=[]; inventory={}
pattern=re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)',re.M)
for p in sources:
 body=clean(p.read_text()); assert not re.search(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',body)
 ns=re.findall(r'^namespace\s+(\S+)',body,re.M); assert len(ns)==1
 entries=[]
 for m in pattern.finditer(body):
  n=ns[0]+'.'+m['name']; (private if m['private'] else public).append(n)
  entries.append(dict(name=n,private=bool(m['private'])))
 inventory[rel(p)]=entries
assert len(public)==len(set(public));save('declarations.json',inventory)
probe=EV/'DeclarationInventory.lean'
probe.write_text('import HalfspaceLevelTransport\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let targets : Array Name := #['+', '.join('`'+n for n in names)+']\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      let m := env.header.moduleNames[idx.toNat]!\n      if targets.contains m then\n        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n')
whole=EV/'WholeDeclarationAudit.lean'
whole.write_text('import HalfspaceLevelTransport\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let targets : Array Name := #['+', '.join('`'+n for n in names)+']\n  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]\n  liftIO do\n    for m in env.header.moduleNames do\n      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      let m := env.header.moduleNames[idx.toNat]!\n      if targets.contains m then\n        let axioms ← collectAxioms n\n        unless axioms.all (allowed.contains ·) do throwError "Disallowed axioms for {n}: {axioms}"\n        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axioms.toList}"\n')
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=os.pathsep.join([str(OBJ),str(REF)]+list(map(str,base)))
save('environment.json',dict(LEAN_PATH=env['LEAN_PATH'],tool=str(TOOL),source_search_paths=list(map(str,search)),new_target_fallbacks=[]))
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():tracked.add((d/n).resolve())
tracked.update({Path(__file__).resolve(),TOOL,cfgfile,W/'source-order.json',W/'source-freeze.json',W/'reference-freeze.json',probe,whole,priorfile,peer/'REPORT.md',peer/'REVIEW_FREEZE.json',peer/'evidence/fresh-object-hashes.json',ROOT/'research/build435stable/verify-current.py',EV/'environment.json',EV/'cache-provenance.json',EV/'accepted-research-provenance.json',EV/'resolved-header-sources.json',EV/'declarations.json'})
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before)
print('fresh3+unchanged-reference1',len(public),'public',len(resolved),'actualheaders',len(before),'hashes',flush=True)
runs=[]
def run(p,out=None):
 cmd=[str(TOOL),'-DmaxHeartbeats=2000000','--root='+str(p.parent),str(p)]+(['-o',str(out)] if out else [])
 start=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(p.stem+'.log')).write_text(log)
 runs.append(dict(stage=p.stem,command=cmd,exit_code=r.returncode,warnings=log.count('warning:'),diagnostic_bytes=len(log.encode()),seconds=round(time.monotonic()-start,3)))
 save('runs.json',runs);print(p.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);raise SystemExit(r.returncode)
 return log
for n,p in zip(names,sources):
 out=(REF/Path(*n.split('.')).with_suffix('.olean')) if n==refname else OBJ/(p.stem+'.olean')
 out.parent.mkdir(parents=True,exist_ok=True)
 run(p,out)
compiled=[]; actual=[]
for line in run(probe).splitlines():
 if not line.startswith('DECL\t'):continue
 _,m,n,internal,priv=line.split('\t');compiled.append(dict(module=m,name=n,internal=internal,private=priv))
 if internal==priv=='false':actual.append(n)
assert set(public)<=set(actual)
extra=sorted(set(actual)-set(public)); queries=public+extra
save('compiled-declarations.json',compiled)
audit=EV/'AxiomAudit.lean';audit.write_text('import HalfspaceLevelTransport\n'+''.join('#print axioms '+n+'\n' for n in queries))
log=run(audit)
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
by={n:sorted(x.strip() for x in a.split(',') if x.strip()) for n,a in re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log,re.M)}
by.update({n:[] for n in re.findall(r"^'([^']+)' does not depend on any axioms",log,re.M)})
save('axioms-by-declaration.json',by)
wholelog=run(whole)
wholedecs=[];loaded={}
for line in wholelog.splitlines():
 if line.startswith('LOAD\t'):
  _,n,p=line.split('\t');loaded[n]=p
 elif line.startswith('DECL\t'):
  _,m,n,internal,priv,ax=line.split('\t');wholedecs.append(dict(module=m,name=n,internal=internal,private=priv,axioms=ax))
assert {d['name'] for d in wholedecs}=={d['name'] for d in compiled}
assert set(loaded)==set(resolved),('header-loader mismatch',set(loaded)^set(resolved))
for n,logical in loaded.items():
 expected=(REF/Path(*n.split('.')).with_suffix('.olean')) if n==refname else ((OBJ/(n+'.olean')) if n in names else ROOT/cache[n]['physical_path'])
 assert Path(logical).resolve()==expected.resolve(),('unexpected loader fallback',n,logical,expected)
save('whole-declaration-axioms.json',wholedecs);save('actual-loader-paths.json',loaded)
after=hashes();save('hashes-after.json',after)
save('fresh-object-hashes.json',{rel(p):sha(p) for p in sorted(list(OBJ.rglob('*'))+list(REF.rglob('*'))) if p.is_file() and not p.is_symlink()})
counts={n:sum(c['module']==n and c['internal']==c['private']=='false' for c in compiled) for n in names}
passed=len(runs)==7 and all(r['exit_code']==r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:4]) and reported==queries and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in by.values()) and before==after
v=dict(source_count=3,unchanged_reference_sources_freshly_rebuilt=reffreeze,sources=freeze,source_order=order,compiled_public_count_by_module=counts,public_count=len(queries),source_public_count=len(public),private_helper_count=len(private),all_compiled_declaration_count=len(wholedecs),all_compiled_private_and_generated_axioms_checked=True,actual_loader_matches_recorded_cache=True,all_public_queries=queries,generated_public=extra,axioms_by_declaration=by,runs=runs,actual_header_count=len(resolved),implicit_Init_included=True,reused_old_object_count=len(cache),accepted_research_cache_count=len(research),tracked_hash_count=len(before),hashes_unchanged=before==after,new_target_objects_rebuilt_from_absent=True,new_target_fallbacks=[],independent_review=True,actual_complete_suspension_flow_produced=True,entire_original_halfspace_zero_and_sublevel_transport=True,only_active_zero_cylinder_assumed_compact=True,both_spatial_maps_compactly_supported=True,whole_boundary_hyperplane_invariance_proved=True,normal_square_diffeomorphism_used=False,actual_W_localization_proved=False,original_actual_capped_slab_attachment_proved=False,boundaryless_W_assumed=False,product_or_original_theorem_proved=False,toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass']=passed;save('verification.json',v);print('FINAL',passed,'public',len(queries),counts,flush=True)
raise SystemExit(0 if passed else 1)
