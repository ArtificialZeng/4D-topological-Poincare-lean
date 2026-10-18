"""Independent fresh2 using the older ROOT-accepted NONAUTHOR core peer ledger.
Fresh inversion reference and seed target slots are empty. No old pending-seed,
author/development target object, DG or PoincareLib dependency is selectable.
"""
from pathlib import Path
from datetime import datetime,timezone
import os,json,re,hashlib,subprocess,time
W=Path(__file__).resolve().parent;A=W.parent/'puncture_ray_seed_primitive';C=W.parent/'contractible_enclosing_core_peer'
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');B=L/'stable435/formal/.lake/packages/mathlib';T=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
E=W/'evidence';O=E/'objects';RM='Mathlib.Geometry.Euclidean.Inversion.Basic';NM='PunctureRaySeedPrimitive';fresh=[RM,NM]
S=A/(NM+'.lean');R=B/Path(*RM.split('.')).with_suffix('.lean');sources={RM:R,NM:S}
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p);assert h is None or v==h,('Drift',str(p),v,h)
 assert str(p) not in controls or controls[str(p)]==v;controls[str(p)]=v
lock=read(W/'AUTHOR_LOCK.json');pin(A/'FINAL_FREEZE.json',lock['author_final_sha256']);af=read(A/'FINAL_FREEZE.json')
for rel,row in af['files'].items():
 assert not Path(rel).is_absolute() and '..' not in Path(rel).parts
 pin(A/rel,row['sha256'] if isinstance(row,dict) else row)
pin(A/'evidence/verification.json',lock['author_verification_sha256']);av=read(A/'evidence/verification.json')
assert av['pass'] and av['unconfirmed_old_source_main_pairs']==0
pin(S,lock['source_sha256']);assert len(S.read_text().splitlines())==292
assert read(A/'evidence/hashes-before.json')==read(A/'evidence/hashes-after.json')
apairs=read(A/'evidence/inherited-source-object-pairs.json');apr=read(A/'evidence/actual-loader.json');assert set(apr)==set(apairs)|set(fresh)
# Independent old ledger: exact previous nonauthor core gate, not the new author bank.
pin(C/'FINAL_REVIEW_FREEZE.json','b9284ef55f966f7fe9107093bcf4a6cfa056f89dd250c82aa275e437ae3ebebd');cf=read(C/'FINAL_REVIEW_FREEZE.json')
for n in ['evidence/verification.json','evidence/actual-loader.json','evidence/hashes-before.json','evidence/hashes-after.json','evidence/fresh-source-object-pairs.json','evidence/inherited-source-object-pairs.json']:
 pin(C/n,cf['files'][n]['sha256'])
ch=read(C/'evidence/hashes-before.json');assert ch==read(C/'evidence/hashes-after.json')
co=read(C/'evidence/inherited-source-object-pairs.json');cn=read(C/'evidence/fresh-source-object-pairs.json')
assert all(m in co or m in cn for m in apairs)
assert all(not m.startswith(('DifferentialGeometry.','Poincare4D.','PoincareLib.')) for m in apairs)
assert not E.exists(),'Do not overwrite formal evidence'
E.mkdir();O.mkdir();(E/'logs').mkdir();save=lambda n,x:(E/n).write_text(json.dumps(x,indent=2)+'\n')
pairs={};aliases={};families={};coverage={}
for m,ar in apairs.items():
 assert re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*',m)
 if m in cn:
  cr=cn[m];sh=cr['source_sha256'];oh=cr['object_sha256'];ledger=C/'evidence/fresh-source-object-pairs.json'
 else:
  cr=co[m];sh=cr['source_sha256'];oh=cr['sha256_before'];ledger=C/'evidence/inherited-source-object-pairs.json'
 assert ar['source_sha256']==sh and ar['object_sha256']==oh,('Not paired with accepted core ledger',m)
 src=Path(cr['source']).resolve(strict=True);obj=Path(cr['physical_object']).resolve(strict=True);pin(src,sh);pin(obj,oh)
 dest=O/Path(*m.split('.')).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True);fam=[]
 for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  p=obj.with_suffix(suffix)
  if not p.is_file():continue
  h=oh if suffix=='.olean' else ch.get(str(p))
  if h is None and p.is_relative_to(C):h=cf['files'][str(p.relative_to(C))]['sha256']
  assert h is not None,('No frozen native-family hash',m,str(p));pin(p,h)
  q=O/Path(*m.split('.')).with_suffix(suffix);assert not q.exists() and not q.is_symlink();q.symlink_to(p)
  aliases[str(q)]=str(p.resolve());families[str(p.resolve())]=h;fam.append({'selected':str(q),'physical':str(p.resolve()),'sha256':h})
 assert dest.is_symlink()
 pairs[m]={'source':str(src),'source_sha256':sh,'physical_object':str(obj),'object_sha256':oh,'selected_object':str(dest),'prior_ledger':str(ledger),'prior_ledger_exact_source_and_main':True,'old_not_rebuilt':True,'family':fam}
 coverage[m]={'ledger':str(ledger),'source_sha256':sh,'object_sha256':oh,'new_author_source_main_pair_matched':True}
for m,p in sources.items():
 out=O/Path(*m.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True);assert not out.exists() and not out.is_symlink();pin(p)
pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env.update(LEAN_PATH=str(O),PYTHONDONTWRITEBYTECODE='1')
version=subprocess.check_output([str(T),'--version'],env=env,text=True,timeout=30).strip();assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
save('environment.json',{'tool':str(T),'tool_version':version,'LEAN_PATH':str(O),'fresh_order':fresh,'target_source':str(S),'target_source_sha256':sha(S),'reference_source':str(R),'reference_source_sha256':sha(R),'fresh_slots_initially_absent':True,'author_development_pending_seed_fallback':False,'actual_old_modules':len(pairs),'all_old_match_root_accepted_nonauthor_core_ledger':True,'unpaired_old_modules':0,'DG_PoincareLib_old_seed_imported':False})
save('inherited-source-object-pairs.json',pairs);save('namespace-aliases.json',aliases);save('native-family-bindings.json',families)
save('prior-ledger-coverage.json',{'actual_old_count':len(coverage),'uncovered_old_count':0,'ledger_final_sha256':sha(C/'FINAL_REVIEW_FREEZE.json'),'parent_reported_root_acceptance_integration':'479da646 (peer e44dadc3; core acceptance c111af0b547f0fb7c5d03c56f27265745bd01f1f)','exact_per_module':coverage,'historical_prerequisite_rebuilt_or_newly_reviewed':False})
reader=E/'AllOwned.input';reader.write_text('''import PunctureRaySeedPrimitive
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`Mathlib.Geometry.Euclidean.Inversion.Basic, `PunctureRaySeedPrimitive]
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
#print Poincare4D.PunctureRaySeedPrimitive.exists_puncture_seed
#print Poincare4D.PunctureRaySeedPrimitive.exists_puncture_ray_seed
#print axioms Poincare4D.PunctureRaySeedPrimitive.exists_puncture_ray_seed
section
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
example (p : M) :
    ∃ F : (ℝ × EuclideanSpace ℝ (Fin 3)) → ({p}ᶜ : Set M),
      Topology.IsOpenEmbedding F ∧
      IsProperMap (fun z : {z : ℝ × EuclideanSpace ℝ (Fin 3) // 0 ≤ z.1} => F z.1) :=
  Poincare4D.PunctureRaySeedPrimitive.exists_puncture_seed p
end
''')
for p in [reader,Path(__file__),W/'AUTHOR_LOCK.json',W/'TARGET.md',W/'SEMANTIC_REVIEW.md',W/'BODY_REVIEW.json',E/'environment.json']:pin(p)
save('hashes-before.json',controls);runs=[]
def run(label,p,out=None,root=None):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=8000000']+(['--root='+str(root),str(p),'-o',str(out)] if out else ['--stdin'])
 start=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=None if out else p.read_text(),capture_output=True,text=True,timeout=300)
 text=r.stdout+r.stderr;log=E/'logs'/(label+'.log');log.write_text(text)
 runs.append({'label':label,'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-start,'source_sha256':sha(p),'object_sha256':sha(out) if out and out.exists() else None,'log_sha256':sha(log),'diagnostic_bytes':len(text.encode())});save('runs.json',runs);print(label,r.returncode,len(text.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx|declaration uses .sorry.',text),text[-16000:]
 if out:assert not text
 return text
for m,p in sources.items():run('fresh-'+m,p,O/Path(*m.split('.')).with_suffix('.olean'),B if m==RM else A)
text=run('native-all-owned-exact-target',reader);actual={};decl=[]
for line in text.splitlines():
 if line.startswith('LOAD\t'):
  _,m,p=line.split('\t');assert m not in actual;actual[m]=p
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,axs=line.split('\t');decl.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(pairs)|set(fresh)
assert all(p==str(O/Path(*m.split('.')).with_suffix('.olean')) for m,p in actual.items())
assert len({d['name'] for d in decl})==len(decl)
counts={m:sum(d['module']==m for d in decl) for m in fresh};assert all(counts.values())
for q,t in aliases.items():assert Path(q).is_symlink() and str(Path(q).resolve(strict=True))==t
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decl);save('fresh-source-object-pairs.json',{m:{'source':str(p),'source_sha256':sha(p),'selected_object':actual[m],'physical_object':str(Path(actual[m]).resolve()),'object_sha256':sha(actual[m]),'role':'VERBATIM_MATHLIB_REFERENCE' if m==RM else 'NONAUTHOR_REVIEWED_PRIMITIVE_SEED'} for m,p in sources.items()})
d=[x for x in decl if x['module']==NM]
v={'status':'INDEPENDENT_NONAUTHOR_PRIMITIVE_SEED_FRESH2_ALL_OWNED_EXACT_LEDGER_PASS','reviewer_author':False,'source_sha256':sha(S),'source_lines':292,'author_final_sha256':sha(A/'FINAL_FREEZE.json'),'author_frozen_artifacts_checked':len(af['files']),'fresh_sources':2,'fresh_new_proof_sources':1,'fresh_verbatim_references':1,'zero_source_diagnostics':True,'all_owned':len(decl),'per_module_owned':counts,'new_ordinary_public':sum(not x['internal'] and not x['private'] for x in d),'new_private':sum(x['private'] for x in d),'new_internal_including_private':sum(x['internal'] for x in d),'strict_safety_std3_all_private_generated':True,'literal_original_target_calibration_passed':True,'actual_loader':len(actual),'old_exact_paired_modules':len(pairs),'unpaired_old_modules':0,'old_native_family_files':len(families),'stable_input_hashes':len(controls),'hashes_fixed':True,'old_libraries_rebuilt':False,'fallback_to_author_development_or_pending_seed':False,'DG_PoincareLib_or_old_seed_imported':False,'root_or_opposite_acceptance_claimed':False,'whole_ray_family_tubes_or_Poincare_claimed':False,'finished_utc':datetime.now(timezone.utc).isoformat(),'runs':runs}
save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
