"""Fresh2+umbrella; native follow-up reuses exact accepted old axiom audit."""
from common import *
import importlib.util,os,subprocess,time
mode=sys.argv[1];assert mode in ['fresh','native'];authorization()
assert not (EV/(mode+'-verification.json')).exists()
old=load(EV/'old777-canonical-source-hashes.json');oldobj=load(EV/'old777-native-object-hashes.json');prior=load(EV/'old18857-name-owners.json')
oldmeta=load(PREV/'native-all-owned-metadata.json');assert set(oldmeta)==set(prior)
prov=load(EV/'baseline-native-metadata-provenance.json');assert prov['sha256']==sha(PREV/'native-all-owned-metadata.json')
plan=load(EV/'manifest.json');mods={r['module']:ROOT/r['destination'] for r in plan['sources']};OUT=EV/'fresh-objects'
assert source_inventory()=={**old,**{r['destination']:r['rewritten_sha256'] for r in plan['sources']}}
assert all(sha(p)==h for p,h in oldobj.items())
if mode=='fresh':
 assert not OUT.exists();OUT.mkdir();overlay={}
 for q,h in oldobj.items():
  dest=OUT/Path(q).relative_to(NATIVE);dest.parent.mkdir(parents=True,exist_ok=True);dest.symlink_to(Path(q));overlay[str(dest)]=dict(target=q,sha256=h)
 save('fresh-readonly-overlay.json',overlay)
else:assert load(EV/'fresh-verification.json')['pass'] and load(EV/'default-lake-build.json')['pass']
BASE=list(map(Path,load(PREV/'fresh-environment.json')['LEAN_PATH'].split(':')[1:]));assert all('/research/' not in str(p) for p in BASE)
if mode=='fresh':
 for m in mods:assert not any((p/Path(*m.split('.')).with_suffix('.olean')).exists() for p in BASE)
SEARCH=[FORMAL,ROOT/'stable435/differential-geometry',*sorted(p for p in (FORMAL/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')),TOOL.parent.parent/'src/lean',TOOL.parent.parent/'src/lean/lake']
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
def imports(p):
 out=[];prelude=False
 for l in parser.without_comments(p.read_text()).splitlines():
  l=l.strip()
  if not l or l=='module':continue
  if l=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  out.extend(m[1].split())
 if not prelude and 'Init' not in out:out.insert(0,'Init')
 return out
resolved={};edges={};order=[]
def resolve(m):
 if m in resolved:return
 rel=Path(*m.split('.')).with_suffix('.lean');p=next((b/rel for b in SEARCH if(b/rel).is_file()),None);assert p,m
 resolved[m]=p.resolve();edges[m]=imports(p)
 for d in edges[m]:resolve(d)
 order.append(m)
oldmods={str(Path(p).relative_to('stable435/formal').with_suffix('')).replace('/','.') for p in old}
for m in ['Poincare4D',*sorted(oldmods)]:resolve(m)
assert set(mods)<=set(resolved) and not set(MAP).intersection(resolved)
tracked={str(p):sha(p) for p in resolved.values()};cache={}
for m,p in resolved.items():
 if m in mods or m=='Poincare4D':continue
 rel=Path(*m.split('.')).with_suffix('.olean');q=next((b/rel for b in BASE if(b/rel).is_file()),None);assert q and '/research/' not in str(q.resolve())
 cache[m]=dict(source=str(p),source_sha256=sha(p),object=str(q.resolve()),sha256=sha(q))
 for f in family(q):
  if f.is_file():tracked[str(f.resolve())]=sha(f)
tracked.update(oldobj);tracked.update(load(EV/'accepted-input-locks.json'))
for r in plan['sources']:assert peer_record(r['original_module'])==r['peer_review']
for p in [Path(__file__),EV/'common.py',TOOL,EV/'ROOT_AUTHORIZATION.json',EV/'PREFLIGHT_FREEZE.json',EV/'manifest.json',EV/'promotion.json',PREV/'native-all-owned-metadata.json']:
 tracked[str(p.resolve())]=sha(p)
for p,h in load(EV/'baseline-config-and-umbrella-hashes.json').items():
 if p!=str(FORMAL/'Poincare4D.lean'):assert sha(p)==h
 tracked[p]=sha(p)
query=EV/(mode+'-AllDeclarations.lean')
audit='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[TARGETS]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m == `Poincare4D then throwError "Unexpected umbrella declaration {n}"
      if m.toString.startsWith "Poincare4D." then
        let ib := Lean.Compiler.getImplementedBy? env n
        let ownAxiom := match ci with | .axiomInfo _ => true | _ => false
        liftIO <| IO.println ("FLAGS\\t" ++ (Json.mkObj [
          ("module",toJson m.toString),("name",toJson n.toString),
          ("internal",toJson n.isInternalDetail),("private",toJson (isPrivateName n)),
          ("unsafe",toJson ci.isUnsafe),("partial",toJson ci.isPartial),
          ("own_axiom",toJson ownAxiom),("implemented_by",toJson (ib.map Name.toString))]).compress)
        if targets.contains m then
          if ci.isUnsafe || ci.isPartial || ownAxiom || ib.isSome then throwError "Unsafe new declaration {n}"
          let ax ← collectAxioms n
          unless ax.all (allowed.contains ·) do throwError "Unexpected new axioms {n}: {ax}"
          liftIO <| IO.println ("DECL\\t" ++ (Json.mkObj [
            ("module",toJson m.toString),("name",toJson n.toString),
            ("internal",toJson n.isInternalDetail),("private",toJson (isPrivateName n)),
            ("axioms",toJson (ax.toList.map Name.toString))]).compress)
'''.replace('TARGETS',', '.join('`'+m for m in sorted(mods)))
query.write_text('import Poincare4D\n'+''.join('import '+m+'\n' for m in sorted(oldmods))+audit)
tracked[str(query)]=sha(query)
env=os.environ.copy()
for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
env['PATH']=str(TOOL.parent)+':'+env.get('PATH','')
if mode=='fresh':env['LEAN_PATH']=':'.join(map(str,[OUT]+BASE))
save(mode+'-environment.json',dict(tool=str(TOOL),cwd=str(FORMAL),LEAN_PATH=env.get('LEAN_PATH'),research_target_fallback=False,old_axiom_audit_reused_exact=True,new_axiom_queries_only=True))
tracked[str(EV/(mode+'-environment.json'))]=sha(EV/(mode+'-environment.json'))
save(mode+'-source-headers.json',{m:str(p) for m,p in resolved.items()});save(mode+'-import-edges.json',edges);save(mode+'-dependency-order.json',order);save(mode+'-native-cache-reuse.json',cache);save(mode+'-hashes-before.json',tracked)
runs=[]
def run(stage,source,output=None):
 cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(FORMAL if output else EV),str(source)]
 if mode=='native':cmd=[str(TOOL.with_name('lake')),'env','lean','-DautoImplicit=false','-DmaxHeartbeats=8000000',str(source)]
 if output:output.parent.mkdir(parents=True,exist_ok=True);cmd+=['-o',str(output)]
 start=time.monotonic();p=subprocess.run(cmd,cwd=FORMAL,env=env,capture_output=True,text=True);text=p.stdout+p.stderr;(EV/(mode+'-'+stage+'.log')).write_text(text)
 runs.append(dict(stage=stage,command=cmd,exit_code=p.returncode,seconds=time.monotonic()-start,diagnostic_bytes=len(text.encode())));save(mode+'-runs.json',runs)
 assert p.returncode==0 and 'error:' not in text and 'warning:' not in text,text[-4000:]
 if output:assert not text
 print(mode,stage,'PASS',flush=True);return text
if mode=='fresh':
 for m in order:
  if m in mods:run(m,mods[m],OUT/Path(*m.split('.')).with_suffix('.olean'))
 run('Poincare4D',FORMAL/'Poincare4D.lean',OUT/'Poincare4D.olean')
text=run('all-declarations',query);loaded={};flags={};decl=[]
for l in text.splitlines():
 if l.startswith('LOAD\t'):
  _,m,q=l.split('\t');loaded[m]=q
 elif l.startswith('FLAGS\t'):
  d=json.loads(l.split('\t',1)[1]);assert d['name'] not in flags;flags[d['name']]=d
 elif l.startswith('DECL\t'):decl.append(json.loads(l.split('\t',1)[1]))
census={n:d['module'] for n,d in flags.items()};assert set(loaded)==set(resolved)
for m in set(mods)|{'Poincare4D'}:
 q=(OUT if mode=='fresh' else NATIVE)/Path(*m.split('.')).with_suffix('.olean');assert Path(loaded[m]).resolve()==q.resolve() and q.is_file() and not q.is_symlink()
for m,d in cache.items():assert Path(loaded[m]).resolve()==Path(d['object']) and sha(loaded[m])==d['sha256']
assert not set(MAP).intersection(loaded)
assert {n:d['module'] for n,d in flags.items() if d['module'] in oldmods}==prior
assert {n:d for n,d in flags.items() if n in prior}=={n:{k:v for k,v in d.items() if k!='axioms'} for n,d in oldmeta.items()}
assert len(census)-len(prior)==len(decl) and all(d['module'] in mods for d in decl)
assert all(sha(p)==h for p,h in tracked.items())
assert all(sha(p)==h for p,h in oldobj.items())
assert source_inventory()=={**old,**{r['destination']:r['rewritten_sha256'] for r in plan['sources']}}
if mode=='native':
 assert not any('/research/' in str(Path(q).resolve()) for q in loaded.values())
 assert flags==load(EV/'fresh-flags.json') and census==load(EV/'fresh-canonical-census.json')
 assert {d['name']:d for d in decl}=={d['name']:d for d in load(EV/'fresh-declarations.json')}
counts={m:dict(compiled=sum(d['module']==m for d in decl),public=sum(d['module']==m and not(d['internal'] or d['private']) for d in decl)) for m in mods}
save(mode+'-loader.json',loaded);save(mode+'-canonical-census.json',census);save(mode+'-declarations.json',decl);save(mode+'-flags.json',flags);save(mode+'-module-counts.json',counts);save(mode+'-hashes-after.json',{p:sha(p) for p in tracked})
v=dict(pass_=True,mode=mode,staged_only=False,canonical_writes_performed=True,actual_canonical_source_count=len(source_inventory()),all_canonical_name_owner_count=len(census),new_compiled_count=len(decl),module_counts=counts,whole_source_builds_zero_diagnostics=True,new_source_warning_count=0,new_private_generated_public_strict_safety_pass=True,new_direct_axiom_query_count=len(decl),axioms=sorted({a for d in decl for a in d['axioms']}),reused_old_standard_axiom_query_count=len(prior),reused_old_axiom_evidence=str((PREV/'integration-verification.json').relative_to(ROOT)),reused_old_axiom_evidence_sha256=sha(PREV/'integration-verification.json'),old_source_artifacts_owners_and_all_flags_exactly_preserved=True,old_all_axioms_not_freshly_requeried=True,actual_loader_count=len(loaded),tracked_hash_count=len(tracked),all_hashes_unchanged=True,no_author_or_research_short_target_fallback=True,integrator_authored=[],integrator_peer_reviewed_targets=[],original_poincare_formalization_complete=False)
v['pass']=v.pop('pass_');save(mode+'-verification.json',v)
if mode=='native':
 save('default-native-new-object-hashes.json',{str(q):sha(q) for m in set(mods)|{'Poincare4D'} for q in family(NATIVE/Path(*m.split('.')).with_suffix('.olean')) if q.is_file()})
progress(mode+'_complete',status='metadata_reconciliation_pending',canonical_source_count=len(source_inventory()),canonical_name_owner_count=len(census),new_compiled_count=len(decl))
print(mode.upper(),'PASS',len(source_inventory()),len(census),len(decl),flush=True)
