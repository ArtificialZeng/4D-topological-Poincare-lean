"""Audit actual freshly built reference module owners, and n4,p1,q2 consumers."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re,os,subprocess,time
W=Path(__file__).resolve().parent;E=W/'build-01';O=E/'objects';S=E/'sources'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();save=lambda n,x:(E/n).write_text(json.dumps(x,indent=2)+'\n')
assert read(E/'result.json')['status']=='VERBATIM_REFERENCE_BUILD_PASS_PENDING_NATIVE_AUDIT'
cfg=read(E/'environment.json');tool=Path(cfg['tool']);assert sha(tool)==cfg['tool_sha256']
fresh=read(E/'source-order.json');sources=read(E/'source-freeze.json');old=read(E/'inherited-source-object-pairs.json');controls=read(E/'hashes-before.json');runs=read(E/'runs.json')
# The direct generic/subtype specializations contain no supplied Newman premise.
p=S/'NewmanReferenceCheck.lean';p.write_text('''import DifferentialGeometry.Topology.Engulfing.NewmanTheorem
set_option autoImplicit false
namespace NewmanReferenceCheck
open DifferentialGeometry.Topology.Engulfing
theorem four_one_two (M : Type*) [MetricSpace M] :
    relativeNewmanAt M 4 1 2 := relative_newman_at M 4 1 2
theorem complement_four_one_two (M : Type*) [MetricSpace M] (C : Set M) :
    relativeNewmanAt (Cᶜ : Set M) 4 1 2 := relative_newman_at (Cᶜ : Set M) 4 1 2
end NewmanReferenceCheck
''')
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env.update(LEAN_PATH=str(O),PYTHONDONTWRITEBYTECODE='1')
def run(label,source,out=None):
 cmd=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000']+(['--root='+str(S),str(source),'-o',str(out)] if out else ['--stdin'])
 start=time.monotonic();z=subprocess.run(cmd,cwd=W,env=env,input=None if out else source.read_text(),capture_output=True,text=True,timeout=600);text=z.stdout+z.stderr;lp=E/'logs'/(label+'.txt');lp.write_text(text);row={'module_or_label':label,'command':cmd,'exit_code':z.returncode,'seconds':round(time.monotonic()-start,3),'source_sha256':sha(source),'log':str(lp),'log_sha256':sha(lp),'diagnostic_bytes':len(text.encode())};runs.append(row);save('audit-runs.json',runs[-2:]);print(label,z.returncode,row['seconds'],row['diagnostic_bytes'],flush=True);assert z.returncode==0 and not re.search(r'error:|sorryAx|declaration uses .sorry.',text),text[-14000:];return text
run('actual-four-one-two-complement-consumers',p,O/'NewmanReferenceCheck.olean')
modules=fresh+['NewmanReferenceCheck'];reader=E/'all-owned-reader.lean';reader.write_text('import NewmanReferenceCheck\nimport Lean\nopen Lean Elab Command in\nrun_cmd do\n let env := (← getEnv).setExporting false\n let targets : Array Name := #['+', '.join('`'+m for m in modules)+''']
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @DifferentialGeometry.Topology.Engulfing.relative_newman_at
#print axioms DifferentialGeometry.Topology.Engulfing.relative_newman_at
#check @NewmanReferenceCheck.complement_four_one_two
''')
text=run('native-all-reference-and-consumer-owned',reader);loaded={};decls=[]
for line in text.splitlines():
 if line.startswith('LOAD\t'):
  _,m,obj=line.split('\t');assert m not in loaded;loaded[m]=obj
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,axs=line.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert len({d['name'] for d in decls})==len(decls)
pairs={}
for m,obj in loaded.items():
 assert obj==str(O/Path(*m.split('.')).with_suffix('.olean')),(m,obj)
 if m in fresh:source=Path(sources[m]['copy']);original=Path(sources[m]['original']);assert sha(source)==sha(original)==sources[m]['sha256'];role='VERBATIM_EXTERNAL_REFERENCE_FRESHLY_BUILT'
 elif m=='NewmanReferenceCheck':source=original=p;role='ACTUAL_SPECIALIZATION_CHECK_NOT_NEW_MATHEMATICAL_CLAIM'
 else:
  assert m in old,('Unbound native loader',m,obj)
  z=old[m];source=original=Path(z['source']);assert sha(source)==z['source_sha256'];assert sha(obj)==z['object_sha256'];role='EXACT_INHERITED_SOURCE_MAIN_REUSE_NOT_FRESH'
 pairs[m]={'source':str(source),'original_source':str(original),'source_sha256':sha(source),'selected_object':obj,'physical_object':str(Path(obj).resolve(strict=True)),'object_sha256':sha(obj),'role':role}
counts={m:sum(d['module']==m for d in decls) for m in modules};assert counts['DifferentialGeometry.Topology.Engulfing.NewmanTheorem']>=2;assert counts['NewmanReferenceCheck']==2
for a,b in read(E/'namespace-aliases.json').items():assert Path(a).is_symlink() and str(Path(a).resolve(strict=True))==b
for name,h in controls.items():assert sha(name)==h,('Input changed during build/audit',name)
save('hashes-after.json',{name:sha(name) for name in controls});save('actual-loader.json',loaded);save('all-owned.json',decls);save('actual-source-object-pairs.json',pairs)
regbytes=sum(q.stat().st_size for q in W.rglob('*') if not q.is_symlink() and q.is_file());assert regbytes<1024**3
v={'schema':'newman-reference-private-build/v1','status':'VERBATIM_NEW_REFERENCE108_AND_ACTUAL_CONSUMER_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'tool':str(tool),'tool_sha256':sha(tool),'tool_version':cfg['version'],'fresh_reference_modules':108,'fresh_DG':102,'fresh_Mathlib':6,'fresh_actual_consumer_check_modules':1,'source_body_or_import_edits':False,'downloaded_modules':0,'new_regular_bytes':regbytes,'artifact_budget':1024**3,'native_all_owned_count':len(decls),'native_reference_owned':sum(d['module']!='NewmanReferenceCheck' for d in decls),'native_consumer_check_owned':2,'per_module_owned':counts,'all_private_generated_included':True,'strict_no_own_axiom_unsafe_partial_implemented_by':True,'standard_three_axioms_only':True,'actual_loader_modules':len(loaded),'inherited_actual_loader_modules':sum(m not in modules for m in loaded),'source_main_pairs_exact':True,'all_original_and_copied_sources_and_old_cache_hashes_unchanged':True,'controlled_readonly_hashes':len(controls),'old_library_rebuilt':False,'old_core_reference74_formal_author_objects_reused_readonly':True,'independent_semantic_audit_of_external_library_claimed':False,'deepseek_object_fallback':False,'official_newman_theorem_4_1_2_input_assumed':False,'public_assembly_engulfing_claimed':False,'original_poincare_claimed':False,'build_runs':runs}
save('verification.json',v);print(json.dumps({k:v[k] for k in ['status','native_all_owned_count','actual_loader_modules','new_regular_bytes','controlled_readonly_hashes']},indent=2),flush=True)
