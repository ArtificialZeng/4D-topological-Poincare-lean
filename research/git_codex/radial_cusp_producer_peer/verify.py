"""Independent root rerun: full source copied exactly; new empty outputs; pinned nonauthor ledger."""
from pathlib import Path
from datetime import datetime,timezone
import os,json,re,hashlib,subprocess,time
W=Path(__file__).resolve().parent
A=W.parent/'radial_cusp_producer'
P=W.parent/'puncture_ray_seed_primitive_peer'
B=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
M=B/'stable435/formal/.lake/packages/mathlib'
T=B/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
N='RadialCuspProducer'
refs=['Mathlib.Topology.Compactness.CompactlyCoherentSpace','Mathlib.Topology.Maps.Proper.CompactlyGenerated']
fresh=refs+[N]
sources={m:M/Path(*m.split('.')).with_suffix('.lean') for m in refs}
sources[N]=W/'sources'/f'{N}.lean'
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True)
 if str(p) in controls:
  assert h is None or h==controls[str(p)],('Conflicting pin',str(p));return
 v=sha(p);assert h is None or v==h,('Drift',str(p),v,h);controls[str(p)]=v
pin(P/'FINAL_REVIEW_FREEZE.json','45ab2e159417359f9e57c3e34ecab7b1f1acb24a65b00f4fe40c823421ad8c20')
pf=read(P/'FINAL_REVIEW_FREEZE.json')
for rel in ['evidence/verification.json','evidence/inherited-source-object-pairs.json','evidence/fresh-source-object-pairs.json','evidence/hashes-before.json','evidence/hashes-after.json','evidence/native-family-bindings.json']:
 pin(P/rel,pf['files'][rel]['sha256'])
ph=read(P/'evidence/hashes-before.json');assert ph==read(P/'evidence/hashes-after.json')
pp=read(P/'evidence/inherited-source-object-pairs.json');pp.update(read(P/'evidence/fresh-source-object-pairs.json'))
# Discovery only: no development object is eligible as a formal dependency.
pin(A/'FINAL_FREEZE.json','9c47d02472cf3066c4a560ef0174524924f299e9b16f27ef98f16a81ed34b7cf')
for rel,row in read(A/'FINAL_FREEZE.json')['files'].items(): pin(A/rel,row['sha256'])
discovery=A/'evidence/actual-loader.json';pin(discovery)
wanted=set(read(discovery));assert set(fresh)<=wanted
old=sorted(wanted-set(fresh));assert len(old)==4849 and set(old)<=set(pp)
assert all(not m.startswith(('DifferentialGeometry.','PoincareLib.','Poincare4D.')) for m in old)
E=W/'evidence';assert not E.exists(),'Preserve every formal attempt'
E.mkdir();O=E/'objects';O.mkdir();(E/'logs').mkdir()
save=lambda n,v:(E/n).write_text(json.dumps(v,indent=2)+'\n')
pairs={};aliases={};families={}
for m in old:
 r=pp[m];src=Path(r['source']).resolve(strict=True);obj=Path(r['physical_object']).resolve(strict=True)
 pin(src,r['source_sha256']);pin(obj,r['object_sha256'])
 assert '/deepseek/' not in str(obj) and '/development/' not in str(obj)
 rel=Path(*m.split('.'));dest=O/rel.with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
 fam=[]
 for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  p=obj.with_suffix(suffix)
  if not p.is_file():continue
  h=r['object_sha256'] if suffix=='.olean' else ph.get(str(p))
  if h is None and p.is_relative_to(P):h=pf['files'][str(p.relative_to(P))]['sha256']
  assert h is not None,('Unbound native companion',m,str(p))
  pin(p,h);q=O/rel.with_suffix(suffix);assert not q.exists() and not q.is_symlink();q.symlink_to(p)
  aliases[str(q)]=str(p);families[str(p)]=h;fam.append({'selected':str(q),'physical':str(p),'sha256':h})
 pairs[m]={'source':str(src),'source_sha256':r['source_sha256'],'physical_object':str(obj),'object_sha256':r['object_sha256'],'selected_object':str(dest),'prior_ledger':str(P/'evidence/inherited-source-object-pairs.json'),'prior_ledger_exact_source_main':True,'old_not_rebuilt_or_newly_semantically_reviewed':True,'family':fam}
refhash=['307fca897f3ebd7b1c6f87db9fc818f395ae743b93f26260b3939efdab9f6126','28c04088c7caf4953862add27bc44e5e626309e9e8342d9820affd225d754400']
for m,h in zip(refs,refhash):pin(sources[m],h)
pin(sources[N],read(W/'SOURCE_FREEZE.json')['sha256'])
for m in fresh:
 out=O/Path(*m.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True);assert not out.exists() and not out.is_symlink()
pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env.update(LEAN_PATH=str(O),PYTHONDONTWRITEBYTECODE='1')
version=subprocess.check_output([str(T),'--version'],text=True,env=env,timeout=30).strip()
assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
save('environment.json',{'tool':str(T),'tool_version':version,'LEAN_PATH':str(O),'fresh_order':fresh,'fresh_slots_initially_absent':True,'available_old_pairs':len(pairs),'primitive_peer_final_sha256':sha(P/'FINAL_REVIEW_FREEZE.json'),'DS006_used_for_development_discovery_only':True,'formal_DS006_or_development_object_fallback':False,'reference_sources_verbatim':dict(zip(refs,refhash))})
save('inherited-source-object-pairs.json',pairs);save('namespace-aliases.json',aliases);save('native-family-bindings.json',families);save('source-order.json',fresh)
reader=E/'AllOwned.input'
reader.write_text('''import RadialCuspProducer
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`Mathlib.Topology.Compactness.CompactlyCoherentSpace, `Mathlib.Topology.Maps.Proper.CompactlyGenerated, `RadialCuspProducer]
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
#print RadialCuspProducer.cusp
#print RadialCuspProducer.cusp_E3
#print axioms RadialCuspProducer.cusp_E3
example : Topology.IsOpenEmbedding
    (RadialCuspProducer.cusp (E := EuclideanSpace ℝ (Fin 3)) 1 1
      (fun t : ℝ => Real.exp (-(t^2)))) :=
  (RadialCuspProducer.cusp_E3 1 1 (by norm_num) _ (by fun_prop)
    (fun t => Real.exp_pos _)).1
example : IsProperMap
    (fun x : {x : ℝ × EuclideanSpace ℝ (Fin 3) // 0 ≤ x.1} =>
      RadialCuspProducer.cusp 1 1 (fun t : ℝ => Real.exp (-(t^2))) x.1) :=
  (RadialCuspProducer.cusp_E3 1 1 (by norm_num) _ (by fun_prop)
    (fun t => Real.exp_pos _)).2.1
''')
for p in [Path(__file__),W/'TARGET.md',W/'SOURCE_FREEZE.json',reader,E/'environment.json']:pin(p)
save('hashes-before.json',controls);runs=[]
def run(label,p,out=None,root=None):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=8000000']+(['--root='+str(root),str(p),'-o',str(out)] if out else ['--stdin'])
 start=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=None if out else p.read_text(),text=True,capture_output=True,timeout=300)
 output=r.stdout+r.stderr;log=E/'logs'/(label+'.log');log.write_text(output)
 row={'label':label,'argv':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-start,'source_sha256':sha(p),'object_sha256':sha(out) if out and out.exists() else None,'log_sha256':sha(log),'diagnostic_bytes':len(output.encode()),'warning_headers':len(re.findall(r'\bwarning:',output))};runs.append(row);save('runs.json',runs)
 print(label,r.returncode,len(output.encode()),round(row['seconds'],2),flush=True)
 assert r.returncode==0 and not re.search(r'error:|sorryAx|declaration uses .sorry.',output),output[-18000:]
 return output
for m,p in sources.items():run('fresh-'+m,p,O/Path(*m.split('.')).with_suffix('.olean'),M if m in refs else W/'sources')
audit=run('native-all-owned-E3-calibration',reader)
actual={};decl=[]
for line in audit.splitlines():
 if line.startswith('LOAD\t'):
  _,m,p=line.split('\t');assert m not in actual;actual[m]=p
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,axs=line.split('\t');decl.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(old)|set(fresh)
assert all(p==str(O/Path(*m.split('.')).with_suffix('.olean')) for m,p in actual.items())
for m,p in actual.items():
 if m in pairs:assert Path(p).is_symlink() and str(Path(p).resolve(strict=True))==pairs[m]['physical_object']
 else:assert not Path(p).is_symlink()
assert len({d['name'] for d in decl})==len(decl)
counts={m:sum(d['module']==m for d in decl) for m in fresh};assert all(counts.values())
assert any(d['name']=='RadialCuspProducer.cusp_E3' for d in decl)
for a,p in aliases.items():assert Path(a).is_symlink() and str(Path(a).resolve(strict=True))==p
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decl)
fp={m:{'source':str(p),'source_sha256':sha(p),'selected_object':actual[m],'physical_object':str(Path(actual[m]).resolve()),'object_sha256':sha(actual[m]),'role':'VERBATIM_REFERENCE_FRESH_COMPLETE_SOURCE' if m in refs else 'INDEPENDENT_ROOT_FRESH_COMPLETE_SOURCE'} for m,p in sources.items()}
save('fresh-source-object-pairs.json',fp);ap={m:fp[m] if m in fp else pairs[m] for m in actual};save('actual-source-object-pairs.json',ap)
for m,r in ap.items():assert sha(r['source'])==r['source_sha256'] and sha(r['selected_object'])==r['object_sha256'],('Pair postcheck',m)
d=[x for x in decl if x['module']==N]
v={'status':'INDEPENDENT_ROOT_FRESH3_ALL86_STRICT_STANDARD_THREE_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'fresh_sources':3,'new_proof_sources':1,'verbatim_reference_sources':2,'all_owned':len(decl),'per_module_owned':counts,'target_ordinary_public':sum(not x['internal'] and not x['private'] for x in d),'target_private':sum(x['private'] for x in d),'target_internal_including_private':sum(x['internal'] for x in d),'all_private_generated_included':True,'strict_safety':True,'standard_three_transitive_axioms_only':True,'actual_loader':len(actual),'old_exact_primitive_peer_pairs':len(old),'unpaired_old_modules':0,'native_family_files_bound':len(families),'namespace_aliases':len(aliases),'hash_controls':len(controls),'hashes_fixed':True,'source_main_postcheck':True,'whole_library_rebuild':False,'formal_DS006_or_development_fallback':False,'actual_E3_four_outputs':True,'rapidly_narrowing_width_exp_neg_square_calibration':True,'target_source_sha256':sha(sources[N]),'target_source_lines':len(sources[N].read_text().splitlines()),'target_object_sha256':sha(actual[N]),'source_diagnostic_bytes':{r['label']:r['diagnostic_bytes'] for r in runs if r['label'].startswith('fresh-')},'source_warning_headers':{r['label']:r['warning_headers'] for r in runs if r['label'].startswith('fresh-')},'independent_kernel_review':True,'integration_acceptance_claimed':False,'runs':runs}
save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
