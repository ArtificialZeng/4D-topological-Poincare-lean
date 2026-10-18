"""Seven-reference source/object bridge; no library compilation or C81 re-audit."""
import json,hashlib,os,subprocess,time,datetime
from pathlib import Path
W=Path(__file__).resolve().parent;ROOT=W.parents[2]
R=ROOT/'research/terminal_codex_wave_20261018/proper_flow_review/resume-007'
FORMAL=ROOT/'stable435/formal';DG=ROOT/'stable435/differential-geometry'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';EV=W/'evidence'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
save=lambda n,d:(EV/n).write_text(json.dumps(d,indent=2)+'\n')
seven=read(R/'additional-accepted-reference-inputs.json');mods=list(seven)
assert len(mods)==7
stage=R/read(R/'STAGED_FREEZE.json')['staged_gate'];cache=read(R/'staged-cache-selections.json')
headers=read(R/'staged-source-headers.json');promotion=read(R/'promotion.json')
newmods={d['module']for d in promotion['sources']}
native_log=R/'canonical-native-all-owned.log'
loaded={}
for line in native_log.read_text().splitlines():
 if line.startswith('LOAD\t'):
  _,n,p=line.split('\t');q=Path(p);loaded[n]=(q if q.is_absolute()else FORMAL/q).resolve()
assert set(loaded)==set(headers)
controls=[R/n for n in ['additional-accepted-reference-inputs.json','staged-cache-selections.json','staged-source-headers.json','STAGED_FREEZE.json','promotion.json','canonical-native-all-owned.log','run_canonical.py','root-completion/continue_canonical.py','baseline/canonical779-source-hashes.json','baseline/canonical-native-object-hashes.json','baseline/tool-config-and-umbrella-hashes.json']]
controls += [Path(__file__),TOOL,TOOL.with_name('lake')]
controls += [ROOT/'toolchains/lean-4.35.0-darwin_aarch64/src/lean/Lean/Compiler/ModPkgExt.lean',ROOT/'toolchains/lean-4.35.0-darwin_aarch64/src/lean/Lean/Environment.lean']
initial={};exceptions={};native_ref={}
for m,d in seven.items():
 assert sha(d['source'])==d['source_sha256']==cache[m]['source_sha256']
 assert sha(d['object'])==d['object_sha256']==cache[m]['object_sha256']
 p=DG/'.lake/build/lib/lean'/Path(*m.split('.')).with_suffix('.olean')
 assert loaded[m]==p.resolve() and not p.is_symlink()
 native_ref[m]=dict(source=d['source'],source_sha256=d['source_sha256'],accepted_object=d['object'],accepted_object_sha256=d['object_sha256'],native_object=str(p),native_object_sha256=sha(p),accepted_bytes=Path(d['object']).stat().st_size,native_bytes=p.stat().st_size)
 assert native_ref[m]['native_bytes']-native_ref[m]['accepted_bytes']==48
# Preserve the complete old779 source and 2337 non-umbrella compiler-artifact baseline.
oldsrc=read(R/'baseline/canonical779-source-hashes.json');assert len(oldsrc)==779
for p,h in oldsrc.items():assert sha(ROOT/p)==h;initial[str(ROOT/p)]=h
oldobjs=read(R/'baseline/canonical-native-object-hashes.json')
for p,h in oldobjs.items():
 q=Path(p)
 if q.parent==FORMAL/'.lake/build/lib/lean' and q.name.startswith('Poincare4D.'):
  exceptions[p]=dict(before=h,after=sha(q),reason='C81 umbrella already rebuilt by root; not a reference-bridge mutation')
 else:assert sha(q)==h,('old779 object drift',p);initial[p]=h
assert len(exceptions)==3 and len(oldobjs)-len(exceptions)==2337
oldcfg=read(R/'baseline/tool-config-and-umbrella-hashes.json')
for p,h in oldcfg.items():
 if Path(p)==FORMAL/'Poincare4D.lean':
  exceptions[p]=dict(before=h,after=sha(p),reason='Root-authorized C81 umbrella import extension')
 else:assert sha(p)==h,('old config drift',p);initial[p]=h
# Existing canonical log suffices to verify all other selected old objects: no old declaration query.
other=0
for m,p in loaded.items():
 if m in newmods or m=='Poincare4D' or m in seven:continue
 assert p==Path(cache[m]['object']).resolve() and sha(p)==cache[m]['object_sha256'],('unrelated object drift',m)
 initial[str(p)]=sha(p);other+=1
save('preserved-old-baseline.json',dict(old_sources=779,old_nonumbrella_artifacts=2337,other_old_selected_objects=other,explicit_existing_root_umbrella_exceptions=exceptions))
save('seven-source-objects.json',native_ref)
# Genuine environments: staged accepts its cached seven; native uses Lake's existing search path only.
baseenv={k:v for k,v in os.environ.items()if k not in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT']}
baseenv['PATH']=str(TOOL.parent)+':'+baseenv.get('PATH','')
q=subprocess.run([str(TOOL.with_name('lake')),'env','printenv','LEAN_PATH'],cwd=FORMAL,env=baseenv,capture_output=True,text=True)
assert q.returncode==0 and not q.stderr,q.stderr
nativepath=q.stdout.strip();assert nativepath
stagedpath=str(stage/'objects')
save('environments.json',dict(tool=str(TOOL),native_LEAN_PATH=nativepath,staged_LEAN_PATH=stagedpath,no_library_build=True,no_81_target_import=True))
# Native setup records prove the package identity passed by the actual build.
setups={}
for m in mods:
 p=DG/'.lake/build/ir'/Path(*m.split('.')).with_suffix('.setup.json')
 d=read(p);assert d['package']=='DifferentialGeometry' and d['name']==m
 setups[m]={k:v for k,v in d.items()if k not in ['importArts','plugins','dynlibs']}
 controls.append(p)
 p=DG/'.lake/build/lib/lean'/Path(*m.split('.')).with_suffix('.trace');controls.append(p)
save('native-build-setup-summary.json',setups)
query_base=''.join('import '+m+'\n'for m in mods)+'''import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ModPkgExt

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[TARGETS]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for _h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if targets.contains m then
      liftIO <| IO.println ("PACKAGE\\t" ++ (Json.mkObj [
        ("module",toJson m.toString),
        ("package",toJson (env.getModulePackageByIdx? i))]).compress)
      let filename ← findOLean m
      let (md, region) ← liftIO <| readModuleData filename
      let extkeys := md.entries.map fun e => e.1.toString
      unless extkeys.contains "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt" do throwError "Package extension key absent {m}: {extkeys}"
      liftIO <| IO.println ("MODULEDATA\\t" ++ (Json.mkObj [
        ("module",toJson m.toString),("isModule",toJson md.isModule),
        ("imports",toJson (reprStr md.imports)),
        ("constNames",toJson (md.constNames.map Name.toString)),
        ("extraConstNames",toJson (md.extraConstNames.map Name.toString)),
        ("extension_sizes",toJson (md.entries.map fun e => (e.1.toString,e.2.size)))]).compress)
      let normalized := { md with entries := md.entries.filter (fun e => e.1.toString != "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt") }
      liftIO <| saveModuleData (System.FilePath.mk "NORMALIZED" / (m.toString ++ ".olean")) m normalized
      let _ := region
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        let ib := Lean.Compiler.getImplementedBy? env n
        let axs ← collectAxioms n
        liftIO <| IO.println ("DECL\\t" ++ (Json.mkObj [
          ("module",toJson m.toString),("name",toJson n.toString),
          ("internal",toJson n.isInternalDetail),("private",toJson (isPrivateName n)),
          ("level_params",toJson (ci.levelParams.map Name.toString)),
          ("type_hash",toJson ci.type.hash.toNat),("value_hash",toJson ((ci.value? true).map fun e => e.hash.toNat)),
          ("unsafe",toJson ci.isUnsafe),("partial",toJson ci.isPartial),
          ("own_axiom",toJson ci.isAxiom),("implemented_by",toJson (ib.map Name.toString)),
          ("axioms",toJson (axs.toList.map Name.toString))]).compress)
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || ib.isSome then throwError "Unsafe reference {n}"
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
'''.replace('TARGETS',','.join('`'+m for m in mods))
# Write both read-only audit inputs before the hash lock. Derived normalization files never serve as imports.
queries={}
for role in ['staged','native']:
 out=EV/('normalized-'+role);out.mkdir(exist_ok=False)
 p=W/(role+'-query.lean');p.write_text(query_base.replace('NORMALIZED',str(out)))
 queries[role]=p;controls.append(p)
# Actual prior read-only loader (captured before the initial audit's package-key spelling error).
prior=read(W/'prior-reference-loader.json');controls.append(W/'prior-reference-loader.json')
assert all(m in headers and m in cache for m in prior)
for m,oldpath in prior.items():
 d=cache[m];src=Path(d['source']);assert sha(src)==d['source_sha256']
 a=Path(oldpath);b=loaded[m]
 assert a==Path(d['object']).resolve() and sha(a)==d['object_sha256']
 if m not in seven:assert a==b and sha(b)==d['object_sha256']
 initial[str(src)]=sha(src)
 for obj in [a,b]:
  for f in obj.parent.glob(obj.stem+'.*'):
   if f.is_file():initial[str(f.resolve())]=sha(f)
for p in controls:initial[str(p)]=sha(p)
# Track both actual reference families, then actual recursively selected dependencies after reader execution.
for m,d in seven.items():
 for p in [Path(d['object']),Path(native_ref[m]['native_object'])]:
  for f in p.parent.glob(p.stem+'.*'):
   if f.is_file():initial[str(f.resolve())]=sha(f)
save('hashes-before.json',initial)
runs=[];roles={}
def run(role,path):
 env={**baseenv,'LEAN_PATH':path}
 cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','-DmaxRecDepth=100000','--stdin']
 t=time.monotonic();p=subprocess.run(cmd,input=queries[role].read_text(),cwd=FORMAL,env=env,capture_output=True,text=True)
 log=p.stdout+p.stderr;(EV/(role+'.log')).write_text(log)
 runs.append(dict(role=role,command=cmd,exit_code=p.returncode,seconds=time.monotonic()-t,output_bytes=len(log.encode())));save('runs.json',runs)
 print(role,p.returncode,len(log.encode()),flush=True)
 assert p.returncode==0 and 'error:'not in log and 'warning:'not in log,log[-5000:]
 out=dict(loader={},declarations={},package={},moduledata={})
 for l in log.splitlines():
  if l.startswith('LOAD\t'):
   _,m,f=l.split('\t');p=Path(f);p=(p if p.is_absolute()else FORMAL/p).resolve();out['loader'][m]=str(p)
  else:
   for tag,key in [('DECL','declarations'),('PACKAGE','package'),('MODULEDATA','moduledata')]:
    if l.startswith(tag+'\t'):
     row=json.loads(l.split('\t',1)[1]);n=row.get('name',row['module']);assert n not in out[key]
     if 'axioms'in row:row['axioms']=sorted(row['axioms'])
     out[key][n]=row
 save(role+'-inventory.json',out);return out
roles['staged']=run('staged',stagedpath);roles['native']=run('native',nativepath)
s=roles['staged'];n=roles['native']
assert set(s['loader'])==set(n['loader'])==set(prior)
assert not any(x in newmods or x=='Poincare4D' for x in n['loader'])
assert s['declarations']==n['declarations'],'Actual declaration/type/value/levels/flags/axioms differ'
assert s['moduledata']==n['moduledata'],'Module-data fields other than package payload differ'
for m in mods:
 assert s['package'][m]['package']is None and n['package'][m]['package']=='DifferentialGeometry'
 for role in ['staged','native']:
  expected=Path(seven[m]['object']).resolve()if role=='staged'else Path(native_ref[m]['native_object']).resolve()
  assert Path(roles[role]['loader'][m])==expected
 a=EV/'normalized-staged'/(m+'.olean');b=EV/'normalized-native'/(m+'.olean')
 assert a.read_bytes()==b.read_bytes(),('More than package metadata differs',m)
# Exact recursive selected source/object provenance: only the specified seven may differ.
recursive={}
for m,p in n['loader'].items():
 assert m in headers,('Unexpected reader dependency outside existing header provenance',m)
 d=cache[m];src=Path(d['source']);assert sha(src)==d['source_sha256']
 if m not in seven:
  assert Path(p)==Path(s['loader'][m])==Path(d['object']).resolve() and sha(p)==d['object_sha256'],('Other recursive dependency changed',m)
 recursive[m]=dict(source=str(src),source_sha256=sha(src),accepted_object=s['loader'][m],native_object=p,accepted_sha256=sha(s['loader'][m]),native_sha256=sha(p),sole_allowed_binary_change=m in seven)
 # Reuse already frozen C81 stage source/cache-bank, checking selected companion artifacts only.
 assert str(src) in initial and initial[str(src)]==sha(src)
 for f in Path(p).parent.glob(Path(p).stem+'.*'):
  if f.is_file():assert str(f.resolve())in initial and sha(f)==initial[str(f.resolve())]
save('recursive-provenance.json',recursive)
after={p:sha(p)for p in initial};assert after==initial, 'Read-only input changed'
save('hashes-after.json',after)
save('verification.json',dict(status='SEVEN_REFERENCE_BRIDGE_PASS',pass_bridge=True,
 fresh_library_compiles=0,source_sha_equal_accepted=True,strict_all_owned_standard_three_axioms=True,
 all_owned_declarations=len(n['declarations']),per_module={m:sum(d['module']==m for d in n['declarations'].values())for m in mods},
 raw_type_value_levels_flags_axioms_equal=True,only_module_package_extension_differs=True,
 normalized_entire_moduledata_bytes_equal=True,raw_ast_comparison_method='Exact entire serialized ModuleData byte equality after deleting solely compiler package extension; small expression hashes only index the per-declaration inventory',native_package='DifferentialGeometry',accepted_package=None,
 normalized_artifacts_never_imported=True,actual_recursive_loader=len(n['loader']),
 root_c81_query_repeated=False,old_decl_universe_requeried=False,old779_sources_2337_artifacts_preserved=True,
 unrelated_old_loaded_objects_preserved=other,tracked_hash_count=len(initial),hashes_unchanged=True,
 existing_root_umbrella_changes=exceptions,source_native_objects=native_ref,runs=runs))
print('BRIDGE PASS',len(n['declarations']),len(n['loader']),len(initial),flush=True)
