"""Preserve old flags exactly; enforce strict safety on all newly owned constants.

The first complete-source builds succeeded. The initial expanded audit rejected
an existing compiler helper. This metadata-only completion preserves that run,
does not recompile the ten source files, and compares the entire old baseline.
"""
from common import *
import os,subprocess,time
mode=sys.argv[1];assert mode in ['old','fresh','native']
assert not (EV/(mode+'-complete-verification.json')).exists()
authorization()
old=load(EV/'old768-canonical-source-hashes.json');oldobj=load(EV/'old768-native-object-hashes.json');prior=load(EV/'old18432-name-owners.json')
oldmods={str(Path(p).relative_to('stable435/formal').with_suffix('')).replace('/','.') for p in old}
mods={r['module'] for r in load(EV/'promotion.json')['sources']}
assert all(sha(ROOT/p)==h for p,h in old.items()) and all(sha(p)==h for p,h in oldobj.items())
assert all(sha(p)==h for p,h in load(EV/'fresh-hashes-before.json').items())
runs=load(EV/'fresh-runs.json');assert len(runs)==11 and all(r['exit_code']==0 and r['diagnostic_bytes']==0 for r in runs[:10])
assert runs[-1]['stage']=='all-declarations' and runs[-1]['exit_code']==1
if mode=='old':
 assert 'Unsafe or partial old/new declaration Poincare4D.FinitePinchedNullity.collapse._unsafe_rec' in (EV/'fresh-all-declarations.log').read_text()
 save('fresh-initial-expanded-old-safety-failure.json',dict(only_metadata_audit_failed=True,all_ten_complete_sources_passed=True,source_recompilation_needed=False,original_query_sha256=sha(EV/'fresh-AllDeclarations.lean'),original_log_sha256=sha(EV/'fresh-all-declarations.log'),initial_verification_sha256=sha(EV/'fresh-verification.json'),initial_runs_sha256=sha(EV/'fresh-runs.json'),old_generated_name='Poincare4D.FinitePinchedNullity.collapse._unsafe_rec',proof_changed=False))
 (EV/'fresh-verification-initial-old-safety-expansion.json').write_bytes((EV/'fresh-verification.json').read_bytes())
query=EV/(mode+'-CompleteProjectMetadata.lean')
audit='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let newModules : Array Name := #[TARGETS]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m.toString.startsWith "Poincare4D." then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        let ib := Lean.Compiler.getImplementedBy? env n
        let ownAxiom := match ci with | .axiomInfo _ => true | _ => false
        if newModules.contains m then
          if ci.isUnsafe || ci.isPartial || ownAxiom || ib.isSome then
            throwError "Unsafe/partial/own-axiom/implemented_by new declaration {n}"
        liftIO <| IO.println ("META\\t" ++ (Json.mkObj [
          ("module",toJson m.toString),("name",toJson n.toString),
          ("internal",toJson n.isInternalDetail),("private",toJson (isPrivateName n)),
          ("unsafe",toJson ci.isUnsafe),("partial",toJson ci.isPartial),
          ("own_axiom",toJson ownAxiom),("implemented_by",toJson (ib.map Name.toString)),
          ("axioms",toJson (ax.toList.map Name.toString))]).compress)
        if ci.isUnsafe || ci.isPartial || ownAxiom || ib.isSome then
          liftIO <| IO.println ("DETAIL\\t" ++ (Json.mkObj [
            ("name",toJson n.toString),("type_expr",toJson (reprStr ci.type)),
            ("value_expr",toJson (reprStr (ci.value? true))),
            ("level_params",toJson (ci.levelParams.map Name.toString))]).compress)
'''.replace('TARGETS',', '.join('`'+m for m in sorted(mods)))
query.write_text('import Poincare4D\n'+''.join('import '+m+'\n' for m in sorted(oldmods))+audit)
env=os.environ.copy()
for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
if mode=='native':
 assert load(EV/'default-lake-build.json')['pass']
 env['PATH']=str(TOOL.parent)+':'+env.get('PATH','')
 command=[str(TOOL.with_name('lake')),'env','lean','-DmaxHeartbeats=16000000',str(query)]
else:
 paths=load(EV/'fresh-environment.json')['LEAN_PATH'].split(':')
 env['LEAN_PATH']=':'.join(paths[1:] if mode=='old' else paths)
 command=[str(TOOL),'-DmaxHeartbeats=16000000',str(query)]
tracked={str(p):sha(p) for p in [Path(__file__),query,EV/'common.py',TOOL]}
tracked.update(load(EV/'fresh-hashes-before.json'))
for m in mods|{'Poincare4D'}:
 p=EV/'fresh-objects'/Path(*m.split('.')).with_suffix('.olean')
 assert p.is_file() and not p.is_symlink()
 for q in family(p):
  if q.is_file():tracked[str(q)]=sha(q)
save(mode+'-complete-hashes-before.json',tracked)
start=time.monotonic();p=subprocess.run(command,cwd=FORMAL,env=env,capture_output=True,text=True)
text=p.stdout+p.stderr;log=EV/(mode+'-complete-audit.log');log.write_text(text)
run=dict(command=command,exit_code=p.returncode,seconds=time.monotonic()-start,log_bytes=len(text.encode()),log_sha256=sha(log));save(mode+'-complete-run.json',run)
assert p.returncode==0 and all(l.startswith(('LOAD\t','META\t','DETAIL\t')) for l in text.splitlines()),text[-4000:]
loaded={};meta={};details={}
for line in text.splitlines():
 if line.startswith('LOAD\t'):
  _,m,q=line.split('\t');loaded[m]=q
 elif line.startswith('META\t'):
  d=json.loads(line.split('\t',1)[1]);assert d['name'] not in meta;meta[d['name']]=d
 elif line.startswith('DETAIL\t'):
  d=json.loads(line.split('\t',1)[1]);details[d['name']]=d
census={n:d['module'] for n,d in meta.items()}
assert all(sha(q)==h for q,h in tracked.items())
assert all(sha(q)==h for q,h in oldobj.items())
assert all(sha(ROOT/q)==h for q,h in old.items())
if mode=='old':
 assert census==prior and not mods.intersection(loaded)
 assert 'Poincare4D' in loaded
 cache=load(EV/'fresh-native-cache-reuse.json');assert set(loaded)==set(cache)|{'Poincare4D'}
 umbrella=load(EV/'native-dependency-cache-index.json')['Poincare4D']
 assert Path(loaded['Poincare4D']).resolve()==Path(umbrella['object']) and sha(loaded['Poincare4D'])==umbrella['object_sha256']
 for m,q in loaded.items():
  if m!='Poincare4D':assert Path(q).resolve()==Path(cache[m]['object']) and sha(q)==cache[m]['sha256']
 assert all('/research/' not in str(Path(q).resolve()) for q in loaded.values())
else:
 oldmeta=load(EV/'old-all-owned-metadata.json');assert {n:d for n,d in meta.items() if n in prior}==oldmeta
 assert {n:d['module'] for n,d in meta.items() if d['module'] in oldmods}==prior
 assert details==load(EV/'old-flagged-expression-metadata.json')
 expected=load(EV/'fresh-source-headers.json');assert set(loaded)==set(expected)
 cache=load(EV/'fresh-native-cache-reuse.json')
 for m,d in cache.items():assert Path(loaded[m]).resolve()==Path(d['object']) and sha(loaded[m])==d['sha256']
 for m in mods|{'Poincare4D'}:
  q=(EV/'fresh-objects' if mode=='fresh' else NATIVE)/Path(*m.split('.')).with_suffix('.olean')
  assert Path(loaded[m]).resolve()==q.resolve() and not q.is_symlink()
 assert not set(NAMES).intersection(loaded)
 if mode=='native':
  assert meta==load(EV/'fresh-all-owned-metadata.json')
  assert all('/research/' not in str(Path(q).resolve()) for q in loaded.values())
decl=[{k:d[k] for k in ['module','name','internal','private','axioms']} for d in meta.values() if d['module'] in mods]
counts={m:dict(compiled=sum(d['module']==m for d in decl),public=sum(d['module']==m and not(d['internal'] or d['private']) for d in decl)) for m in sorted(mods)}
save(mode+'-all-owned-metadata.json',meta);save(mode+'-flagged-expression-metadata.json',details)
save(mode+'-complete-loader.json',loaded);save(mode+'-complete-hashes-after.json',{q:sha(q) for q in tracked})
v=dict(pass_=True,phase=mode,actual_loader_count=len(loaded),all_owned_metadata_count=len(meta),old_flagged_implementation_count=len(details),old_flagged_implementations=[meta[n] for n in details],old_flags_axioms_preserved=True,old_flagged_type_value_levels_preserved=True,new_strict_safety_all_pass=True,new_compiled_count=len(decl),all_old_sources_native_artifacts_preserved=True,all_hashes_unchanged=True,whole_ten_source_compile_original_runs_preserved=True,no_source_recompilation=True,recorded_utc=utc())
v['pass']=v.pop('pass_');save(mode+'-complete-verification.json',v)
if mode=='fresh':
 save('fresh-loader.json',loaded);save('fresh-canonical-census.json',census);save('fresh-declarations.json',decl);save('fresh-module-counts.json',counts)
 save('fresh-all-owned-axioms.json',{n:{'module':d['module'],'axioms':d['axioms']} for n,d in meta.items()})
 save('fresh-hashes-after.json',{q:sha(q) for q in load(EV/'fresh-hashes-before.json')})
 final=dict(pass_=True,phase='FRESH_CANONICAL_PASS_DEFAULT_NATIVE_PENDING',recorded_utc=utc(),staged_only=False,canonical_writes_performed=True,actual_canonical_filesystem_source_count=len(source_inventory()),fresh_whole_source_count=10,old_name_owner_count=len(prior),loaded_name_owner_count=len(census),new_compiled_count=len(decl),module_counts=counts,axioms=sorted({a for d in decl for a in d['axioms']}),whole_sources_zero_diagnostics=True,old768_sources_native_artifacts_and18432_name_owners_unchanged=True,actual_loader_count=len(loaded),tracked_hash_count=len(tracked),all_hashes_unchanged=True,no_research_short_module_or_object_fallback=True,whole_project_standard_axioms=True,old_safety_flags_preserved_not_asserted_all_safe=True,new_private_generated_public_strict_safety_pass=True,initial_expanded_old_safety_query_failure_preserved=True,integrator_authored=[],integrator_peer_reviewed_targets=INTEGRATOR_PEER_REVIEWED,original_poincare_formalization_complete=False)
 final['pass']=final.pop('pass_');save('fresh-verification.json',final)
if mode=='native':
 assert census==load(EV/'fresh-canonical-census.json')
 save('default-native-loader.json',loaded);save('default-native-census.json',census);save('default-native-declarations.json',decl)
 save('default-native-new-object-hashes.json',{str(q):sha(q) for m in mods|{'Poincare4D'} for q in family(NATIVE/Path(*m.split('.')).with_suffix('.olean')) if q.is_file()})
 save('default-native-all-owned-axioms.json',{n:{'module':d['module'],'axioms':d['axioms']} for n,d in meta.items()})
 native=dict(pass_=True,recorded_utc=utc(),actual_canonical_source_count=len(source_inventory()),all_canonical_name_owner_count=len(census),new_all_compiled_count=len(decl),new_module_count=9,module_counts=counts,all_new_private_generated_public_std3=True,all_new_names_owners_axioms_equal_fresh=True,old768_sources_native_artifact_hashes_and18432_names_owners_unchanged=True,actual_native_loader_count=len(loaded),research_short_module_and_object_fallback_excluded=True,new_source_warning_count=0,whole_source_builds_zero_diagnostics=True,whole_project_standard_axioms=True,old_safety_flags_preserved_not_asserted_all_safe=True,new_private_generated_public_strict_safety_pass=True,initial_expanded_old_safety_query_failure_preserved=True,original_poincare_formalization_complete=False)
 native['pass']=native.pop('pass_');save('default-native-verification.json',native)
 save('hashes-after-default.json',{q:sha(q) for q in load(EV/'fresh-hashes-before.json')})
 progress('fresh_and_default_native_metadata_complete',status='metadata_reconciliation_pending',canonical_writes_performed=True,canonical_source_count=len(source_inventory()),canonical_name_owner_count=len(census),new_compiled_count=len(decl))
print('COMPLETE METADATA PASS',mode,'all',len(meta),'new',len(decl),'old flagged',len(details),flush=True)
