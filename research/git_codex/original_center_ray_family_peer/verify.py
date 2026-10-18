"""Exact independent fresh2; old joint reference strict failure is explicit, never waived here."""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import hashlib,json,os,re,time,subprocess,traceback
W=Path(__file__).resolve().parent;C=W.parent;J=C/'radial_family_joint_bank';E=W/'evidence';O=E/'objects'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not E.exists(),'Never reuse target outputs'
E.mkdir();O.mkdir();(E/'logs').mkdir();controls={};runs=[]
def save(n,d):(E/n).write_text(json.dumps(d,indent=2)+'\n')
def pin(p,h=None):
 p=Path(p).resolve(strict=True);s=str(p)
 if s not in controls:controls[s]=sha(p)
 assert h is None or controls[s]==h,('source/native drift',s,h,controls[s])
def freeze(root,name,h):
 p=root/name;pin(p,h)
 for n,r in read(p)['files'].items():pin(root/n,r['sha256'])
try:
 freeze(J,'FINAL_FREEZE.json','cb75c96d883c64f3946934cf51a707d10f7baaa18ca6b94b49258609ef522180')
 freeze(C/'regular_ray_homeomorph_transport','FINAL_FREEZE.json','b131bbcb125345e2f136d3cee5b6e0c3517cca100f369117b967b9acb2e4345e')
 sf=read(W/'SOURCE_FREEZE.json');pin(W/'SOURCE_FREEZE.json');pin(__file__)
 order=sf['source_order'];assert order==['RegularRayHomeomorphTransport','OriginalCenterRayFamily']
 for r in sf['author_inputs']:pin(W/r['copy'],r['sha256'])
 for r in sf['sources'].values():pin(r['source'],r['source_sha256']);pin(r['original_source'],r['source_sha256'])
 bank=read(J/'diagnostic_01/actual-source-object-pairs.json');assert len(bank)==5623 and not set(order)&set(bank)
 oldprefix=J/'fresh_gate_02/objects';aliases={};families={};pairs={}
 for m,r in bank.items():
  pin(r['source'],r['source_sha256']);pin(r['physical_object'],r['object_sha256'])
  p=oldprefix/Path(*m.split('.')).with_suffix('.olean');assert p.resolve(strict=True)==Path(r['physical_object']).resolve(strict=True)
  fs=r['family'];fs=[{'physical':k,'sha256':h}for k,h in fs.items()]if isinstance(fs,dict)else fs
  frows=[]
  for f in fs:
   physical=Path(f['physical']).resolve(strict=True);pin(physical,f['sha256']);suffix=''.join(physical.suffixes)
   selected=oldprefix/Path(*m.split('.')).with_suffix(suffix);assert selected.resolve(strict=True)==physical
   aliases[str(selected)]=str(physical);families[str(physical)]=f['sha256'];frows.append({'selected':str(selected),'physical':str(physical),'sha256':f['sha256']})
  pairs[m]=dict(r,selected_object=str(p),family=frows,role='FROZEN_JOINT_BANK_SOURCE_PRODUCTION_REFERENCE9_STRICT_DISPOSITION_PENDING')
 for m in order:
  for prefix in [O,oldprefix]:
   for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
    p=prefix/Path(*m.split('.')).with_suffix(suffix);assert not p.exists()and not p.is_symlink(),('author-target fallback',m,p)
 T=Path(read(J/'fresh_gate_02/environment.json')['tool']);pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
 env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env['LEAN_PATH']=str(O)+os.pathsep+str(oldprefix)
 version=subprocess.check_output([str(T),'--version'],env=env,text=True).strip();assert 'version 4.35.0,'in version
 save('environment.json',{'tool':str(T),'tool_sha256':sha(T),'version':version,'LEAN_PATH':env['LEAN_PATH'],'fresh_sources':order,'initial_target_slots_absent':True,'author_target_or_development_fallback':False,'old_modules':len(pairs),'joint_reference9_strict_disposition':'PENDING','old_joint_strict_FAIL_preserved':True})
 for n,d in [('inherited-source-object-pairs.json',pairs),('native-family-bindings.json',families),('namespace-aliases.json',aliases)]:save(n,d);pin(E/n)
 reader=E/'AllOwned.input';reader.write_text('''import OriginalCenterRayFamily
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let owned : Array Name := #[`RegularRayHomeomorphTransport, `OriginalCenterRayFamily]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for idx in [:env.header.moduleNames.size] do
  let owner := env.header.moduleNames[idx]!
  if owned.contains owner then
   let cs := env.header.moduleData[idx]!.constants
   let mut stored : Array Name := #[]
   for ci in cs do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected strict own target {owner}: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected target axioms {owner}: {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
   let mut indexed : Array Name := #[]
   for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
     if env.header.moduleNames[i.toNat]! == owner then indexed := indexed.push n
   unless indexed.size == stored.size && stored.all indexed.contains do
    throwError "Stored/indexed owner mismatch {owner}: {stored.size}/{indexed.size}"
   liftIO <| IO.println s!"COVERAGE\\t{owner}\\t{stored.size}\\t{indexed.size}"
   for i in env.header.moduleData[idx]!.imports do
    liftIO <| IO.println s!"NATIVEIMPORT\\t{owner}\\t{i.module}\\t{i.isMeta}\\t{i.isExported}\\t{i.importAll}"
#print OriginalCenterRayFamily.exists_original_regular_family
#print OriginalCenterRayFamily.exists_original_chart_regular_family
#print OriginalCenterRayFamily.exists_original_anchored_family
#print OriginalCenterRayFamily.infinite_original_centers_calibration
#print axioms OriginalCenterRayFamily.exists_original_regular_family
#print axioms OriginalCenterRayFamily.exists_original_chart_regular_family
#print axioms OriginalCenterRayFamily.exists_original_anchored_family
#print axioms OriginalCenterRayFamily.infinite_original_centers_calibration
#check LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart.translated_model_center_ne_original
example : ∃ A : LashofTubeAssembly.AnchoredFlatChartFamily OriginalCenterRayFamily.P0 3 (Fin 0),
    (∀ i, A.p i = (Fin.elim0 i : OriginalCenterRayFamily.P0)) ∧
    (∀ i j, i ≠ j → Disjoint (A.U i) (A.U j)) ∧ LocallyFinite A.U := by
 apply OriginalCenterRayFamily.exists_original_anchored_family
   (id : OriginalCenterRayFamily.E4 → OriginalCenterRayFamily.E4) IsOpenEmbedding.id 1 (by norm_num)
   (fun i : Fin 0 => Fin.elim0 i)
 · intro i; exact Fin.elim0 i
 · exact locallyFinite_of_finite _
 · intro i; exact Fin.elim0 i
''');pin(reader);pin(E/'environment.json');save('hashes-before.json',controls)
 def run(label,argv,input=None):
  log=E/'logs'/(label+'.log');start=time.monotonic()
  with log.open('wb')as out:r=subprocess.run(argv,cwd=W,env=env,input=input,stdout=out,stderr=subprocess.STDOUT,timeout=600)
  text=log.read_text();row={'label':label,'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'log_sha256':sha(log),'log_bytes':log.stat().st_size,'warning_headers':re.findall(r'(?m)^.*:\d+:\d+: warning:.*$',text)};runs.append(row);save('runs.json',runs);print(label,r.returncode,row['log_bytes'],flush=True)
  assert r.returncode==0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.',text),text[-6000:]
  return text
 fresh={}
 for m in order:
  row=sf['sources'][m];src=Path(row['source']);out=O/(m+'.olean')
  argv=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W/'sources'),str(src),'-o',str(out),'-i',str(out.with_suffix('.ilean'))]
  run('fresh-'+m,argv);fam={str(p):sha(p)for p in O.iterdir()if p.is_file()and p.name.startswith(m+'.')}
  assert str(out)in fam and all(not Path(p).is_symlink()for p in fam)
  fresh[m]={'source':str(src),'source_sha256':row['source_sha256'],'original_source':row['original_source'],'selected_object':str(out),'physical_object':str(out),'object_sha256':sha(out),'family':fam,'role':'INDEPENDENT_NONAUTHOR_FRESH_COMPLETE_SOURCE'}
 save('fresh-native-before-audit.json',fresh)
 text=run('native-own2-all-stored-and-literal-consumers',[str(T),'-DautoImplicit=false','-DmaxHeartbeats=20000000','--stdin'],reader.read_bytes())
 actual={};decl=[];coverage={};headers={}
 for line in text.splitlines():
  s=line.split('\t')
  if s[0]=='LOAD':assert s[1]not in actual;actual[s[1]]=s[2]
  elif s[0]=='DECL':decl.append({'module':s[1],'name':s[2],'internal':s[3]=='true','private':s[4]=='true','axioms':s[5]})
  elif s[0]=='COVERAGE':coverage[s[1]]={'stored':int(s[2]),'indexed':int(s[3])}
  elif s[0]=='NATIVEIMPORT':headers.setdefault(s[1],[]).append({'module':s[2],'isMeta':s[3]=='true','isExported':s[4]=='true','importAll':s[5]=='true'})
 assert set(actual)==set(pairs)|set(order) and len(actual)==5625
 assert set(coverage)==set(order)and all(v['stored']==v['indexed']==sum(d['module']==m for d in decl)for m,v in coverage.items())
 assert len({d['name']for d in decl})==len(decl)
 for m,r in pairs.items():assert actual[m]==r['selected_object']and str(Path(actual[m]).resolve(strict=True))==r['physical_object']
 for m,r in fresh.items():
  assert actual[m]==r['physical_object']
  for p,h in r['family'].items():assert sha(p)==h
 for p,q in aliases.items():assert str(Path(p).resolve(strict=True))==q
 after={p:sha(p)for p in controls};save('hashes-after.json',after);assert after==controls
 for n,d in [('actual-loader.json',actual),('all-owned.json',decl),('coverage.json',coverage),('fresh-source-object-pairs.json',fresh),('actual-source-object-pairs.json',pairs|fresh),('native-own-direct-imports.json',headers)]:save(n,d)
 counts=Counter(d['module']for d in decl)
 v={'status':'INDEPENDENT_FRESH2_OWN_STRICT_STD3_PASS_COMBINED_REFERENCE9_DISPOSITION_PENDING','at':datetime.now(timezone.utc).isoformat(),'fresh_whole_sources':2,'new_reference_builds':0,'new_target_owned':len(decl),'per_module':dict(counts),'public':sum(not d['internal']and not d['private']for d in decl),'private':sum(d['private']for d in decl),'internal_including_private':sum(d['internal']for d in decl),'stored_indexed_sets_equal':True,'all_private_generated_included':True,'target_strict_flags_and_std3':True,'actual_loader':len(actual),'old_modules':len(pairs),'native_family_files':len(families),'controlled_hashes':len(controls),'before_after_fixed':True,'unpaired_old':0,'fresh_source_warnings':sum(len(r['warning_headers'])for r in runs[:2]),'literal_empty_index_consumer':True,'actual_infinite_collinear_calibration_freshly_compiled':True,'printed_exact_four_original_theorems_and_axioms':True,'whole_chart_domain_LF_not_only_tubes':True,'source_hashes':{m:r['source_sha256']for m,r in fresh.items()},'old_joint_strict_FAIL_preserved':True,'reference9_disposition':'PENDING_ROOT_AND_INDEPENDENT_REVIEW','formal_combined_acceptance':False,'root_acceptance_claimed':False,'full_original_theorem_proved':False}
 save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
except BaseException as error:
 save('FAILURE.json',{'status':'FAILED_ATTEMPT_RETAINED','exception':repr(error),'traceback':traceback.format_exc(),'joint_reference9_still_pending':True});raise
