"""Independent original-center source/native gate with an exact composite peer ledger.
No new author target object or current-only cache entry is a fallback input.
"""
from pathlib import Path
from datetime import datetime,timezone
import os,json,re,hashlib,subprocess,time
W=Path(__file__).resolve().parent;A=W.parent/'puncture_centered_tube';ROOT=W.parents[2]
B=W.parent/'deepseek_ds006_peer/gate_01';PP=W.parent/'puncture_ray_seed_primitive_peer';DP=W.parent/'deepseek_ds007_peer';RP=W.parent/'anchored_tube_recenter_peer'
E=W/'evidence';O=E/'objects';NM='PunctureCenteredTube';S=A/(NM+'.lean')
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');T=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p);assert h is None or v==h,('Drift',str(p),v,h)
 assert str(p) not in controls or controls[str(p)]==v;controls[str(p)]=v

def anchor(path,expected,base):
 pin(path,expected);f=read(path);assert isinstance(f.get('files'),dict)
 for rel,row in f['files'].items():
  assert not Path(rel).is_absolute() and '..' not in Path(rel).parts
  pin(base/rel,row['sha256'] if isinstance(row,dict) else row)
 return f
lock=read(W/'AUTHOR_LOCK.json');af=anchor(A/'FINAL_FREEZE.json',lock['author_final_sha256'],A)
pin(A/'evidence/verification.json',lock['author_verification_sha256']);av=read(A/'evidence/verification.json')
assert av['pass'] and av['old_unpaired_source_main']==0
pin(S,lock['source_sha256']);assert len(S.read_text().splitlines())==99
assert read(A/'evidence/hashes-before.json')==read(A/'evidence/hashes-after.json')
apairs=read(A/'evidence/inherited-source-object-pairs.json');apr=read(A/'evidence/actual-loader.json');assert set(apr)==set(apairs)|{NM}
bf=anchor(B/'FINAL_REVIEW_FREEZE.json','e9757533630c300ab912b42207281f6a6009c2893021b317a990dec383dc39e5',B)
ppf=anchor(PP/'FINAL_REVIEW_FREEZE.json','45ab2e159417359f9e57c3e34ecab7b1f1acb24a65b00f4fe40c823421ad8c20',PP)
dpf=anchor(DP/'FINAL_REVIEW_FREEZE.json','3d25bbfc0c938d39d6a8c584ee1cbf0f7846daaf9ae0a2a832123e0b6c7c5779',ROOT)
rpf=anchor(RP/'FINAL_REVIEW_FREEZE.json','320806709e72f85ca5baa7a32b20f0feb128f32da60281214996f8065f7e3560',ROOT)
bh=read(B/'evidence/hashes-before.json');assert bh==read(B/'evidence/hashes-after.json')
ph=read(PP/'evidence/hashes-before.json');assert ph==read(PP/'evidence/hashes-after.json')
# Build independently from prior peer evidence, not from the new author's role names.
ledger={}
for m,r in read(B/'evidence/actual-source-object-pairs.json').items():
 ledger[m]={'source':r['source'],'source_sha256':r['source_sha256'],'physical_object':r['physical_object'],'object_sha256':r['object_sha256'],'origin':'DS006_NONAUTHOR_BANK','receipt':str(B/'FINAL_REVIEW_FREEZE.json'),'family_hashes':bh,'family_base':str(B),'family_files':bf['files']}
for m,r in read(PP/'evidence/fresh-source-object-pairs.json').items():
 ledger[m]={**r,'origin':'PRIMITIVE_NONAUTHOR_FRESH2','receipt':str(PP/'FINAL_REVIEW_FREEZE.json'),'family_hashes':ph,'family_base':str(PP),'family_files':ppf['files']}
for peer,mf,label in [(DP,dpf,'ROOT_DS007_NONAUTHOR_FRESH5'),(RP,rpf,'ROOT_RECENTER_NONAUTHOR_FRESH1')]:
 outer=read(peer/'verification.json');rawpath=Path(outer['kernel_receipt']);pin(rawpath,outer['kernel_receipt_sha256']);raw=read(rawpath)
 assert raw['axiom_audit_exit']==0 and all(r['exit_code']==0 and not r['diagnostics'] for r in raw['runs'])
 for row in raw['sources']:
  m=row['module'];src=ROOT/row['path'];keys=[k for k in raw['target_object_hashes'] if Path(k).name==m+'.olean'];assert len(keys)==1
  obj=ROOT/keys[0];pin(src,row['sha256']);pin(obj,raw['target_object_hashes'][keys[0]])
  ledger[m]={'source':str(src),'source_sha256':row['sha256'],'physical_object':str(obj),'object_sha256':raw['target_object_hashes'][keys[0]],'origin':label,'receipt':str(peer/'FINAL_REVIEW_FREEZE.json'),'family_hashes':{},'family_base':str(ROOT),'family_files':mf['files']}
assert NM not in ledger and all(m in ledger for m in apairs)
assert not E.exists(),'Never overwrite prior evidence'
E.mkdir();O.mkdir();(E/'logs').mkdir();save=lambda n,x:(E/n).write_text(json.dumps(x,indent=2)+'\n')
pairs={};aliases={};native={};coverage={};counts={}
for m,ar in apairs.items():
 assert re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*',m)
 r=ledger[m];src=Path(r['source']).resolve(strict=True);obj=Path(r['physical_object']).resolve(strict=True)
 assert ar['source_sha256']==r['source_sha256'] and ar['object_sha256']==r['object_sha256'],('Composite source/main mismatch',m)
 pin(src,r['source_sha256']);pin(obj,r['object_sha256'])
 target=O/Path(*m.split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);family=[]
 for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  q=obj.with_suffix(suffix)
  if not q.is_file():continue
  h=r['object_sha256'] if suffix=='.olean' else r['family_hashes'].get(str(q))
  if h is None and q.is_relative_to(Path(r['family_base'])):
   rec=r['family_files'].get(str(q.relative_to(Path(r['family_base']))));h=rec.get('sha256') if isinstance(rec,dict) else rec
  assert h is not None,('Unbound compiler companion',m,str(q),r['origin']);pin(q,h)
  dest=O/Path(*m.split('.')).with_suffix(suffix);assert not dest.exists() and not dest.is_symlink();dest.symlink_to(q)
  aliases[str(dest)]=str(q.resolve());native[str(q.resolve())]=h;family.append({'selected':str(dest),'physical':str(q.resolve()),'sha256':h})
 assert target.is_symlink();counts[r['origin']]=counts.get(r['origin'],0)+1
 pairs[m]={'source':str(src),'source_sha256':r['source_sha256'],'physical_object':str(obj),'object_sha256':r['object_sha256'],'selected_object':str(target),'origin':r['origin'],'prior_receipt':r['receipt'],'family':family,'old_not_rebuilt':True}
 coverage[m]={'origin':r['origin'],'prior_receipt':r['receipt'],'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],'new_author_pair_exactly_matches':True}
assert not (O/(NM+'.olean')).exists()
pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env.update(LEAN_PATH=str(O),PYTHONDONTWRITEBYTECODE='1')
version=subprocess.check_output([str(T),'--version'],env=env,text=True,timeout=30).strip();assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
save('environment.json',{'tool':str(T),'tool_version':version,'LEAN_PATH':str(O),'source':str(S),'source_sha256':sha(S),'fresh_targets':[NM],'initial_target_slot_absent':True,'author_development_target_fallback':False,'composite_old_pair_roles':counts,'unpaired_old_modules':0,'single_original_center_only':True})
save('inherited-source-object-pairs.json',pairs);save('namespace-aliases.json',aliases);save('native-family-bindings.json',native);save('composite-ledger-coverage.json',{'old_modules':len(pairs),'uncovered':0,'role_counts':counts,'per_module':coverage,'old_prerequisite_scope_not_upgraded':True})
reader=E/'AllOwned.input';reader.write_text('''import PunctureCenteredTube
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `PunctureCenteredTube then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#print Poincare4D.PunctureCenteredTube.exists_centered_puncture_chart
#print Poincare4D.PunctureCenteredTube.exists_original_point_omission
#print Poincare4D.PunctureCenteredTube.exists_original_neighborhood_omission
#print axioms Poincare4D.PunctureCenteredTube.exists_original_neighborhood_omission
open Set Topology TopologicalSpace LashofTubeAssembly.AnchoredFlatChartFamily in
example {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] (p : M)
    [MetrizableSpace ({p}ᶜ : Set M)] [ContractibleSpace ({p}ᶜ : Set M)]
    (q : ({p}ᶜ : Set M)) :
    ∃ r : RegularRayChart ({p}ᶜ : Set M) 3, r.center = q :=
  Poincare4D.PunctureCenteredTube.exists_centered_puncture_chart p q
open Set Topology TopologicalSpace in
example {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] (p : M)
    [MetrizableSpace ({p}ᶜ : Set M)] [ContractibleSpace ({p}ᶜ : Set M)]
    (q : ({p}ᶜ : Set M)) :
    ∃ U : Set ({p}ᶜ : Set M), IsOpen U ∧ q ∈ U ∧
      ∃ Ψ : C(unitInterval × ({p}ᶜ : Set M), ({p}ᶜ : Set M)),
        (∀ x, Ψ (0, x) = x) ∧
        (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
        Disjoint (range fun x => Ψ (1, x)) U :=
  Poincare4D.PunctureCenteredTube.exists_original_neighborhood_omission p q
''')
for p in [reader,Path(__file__),W/'AUTHOR_LOCK.json',W/'TARGET.md',W/'SEMANTIC_REVIEW.md',W/'BODY_REVIEW.json',E/'environment.json']:pin(p)
save('hashes-before.json',controls);runs=[]
def run(label,p,out=None):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=8000000']+(['--root='+str(A),str(p),'-o',str(out)] if out else ['--stdin'])
 start=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=None if out else p.read_text(),capture_output=True,text=True,timeout=300);text=r.stdout+r.stderr;log=E/'logs'/(label+'.log');log.write_text(text)
 runs.append({'label':label,'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-start,'source_sha256':sha(p),'object_sha256':sha(out) if out and out.exists() else None,'log_sha256':sha(log),'diagnostic_bytes':len(text.encode())});save('runs.json',runs);print(label,r.returncode,len(text.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx|declaration uses .sorry.',text),text[-16000:]
 if out:assert not text
 return text
run('fresh-PunctureCenteredTube',S,O/(NM+'.olean'));text=run('native-all-owned-original-target',reader);actual={};decl=[]
for line in text.splitlines():
 if line.startswith('LOAD\t'):
  _,m,p=line.split('\t');assert m not in actual;actual[m]=p
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,axs=line.split('\t');decl.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(pairs)|{NM};assert all(p==str(O/Path(*m.split('.')).with_suffix('.olean')) for m,p in actual.items())
assert decl and len({d['name'] for d in decl})==len(decl)
for q,t in aliases.items():assert Path(q).is_symlink() and str(Path(q).resolve(strict=True))==t
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decl);save('fresh-source-object-pairs.json',{NM:{'source':str(S),'source_sha256':sha(S),'selected_object':actual[NM],'physical_object':str(Path(actual[NM]).resolve()),'object_sha256':sha(actual[NM])}})
v={'status':'INDEPENDENT_NONAUTHOR_ORIGINAL_CENTERED_PUNCTURE_TUBE_FRESH1_ALL_OWNED_PASS','reviewer_author':False,'source_sha256':sha(S),'source_lines':99,'author_final_sha256':sha(A/'FINAL_FREEZE.json'),'author_artifacts_checked':len(af['files']),'fresh_sources':1,'zero_source_diagnostics':True,'all_owned':len(decl),'ordinary_public':sum(not d['internal'] and not d['private'] for d in decl),'private':sum(d['private'] for d in decl),'internal_including_private':sum(d['internal'] for d in decl),'strict_safety_std3_all_private_generated':True,'literal_original_target_calibration_passed':True,'actual_loader':len(actual),'old_exact_paired_modules':len(pairs),'unpaired_old_modules':0,'old_composite_roles':counts,'native_family_files':len(native),'stable_input_hashes':len(controls),'hashes_fixed':True,'old_libraries_rebuilt':False,'author_development_target_fallback':False,'new_centered_chart_supplied_as_input':False,'P_metrizability_contractibility_explicit':True,'family_or_Poincare_claimed':False,'root_or_opposite_acceptance_claimed':False,'finished_utc':datetime.now(timezone.utc).isoformat(),'runs':runs}
save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
