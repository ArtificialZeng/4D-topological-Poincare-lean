"""Independent DS013 full-source review; accepted old bank only."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,os,re,subprocess,time,traceback
W=Path(__file__).resolve().parent; C=W.parent
A=Path('/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-013-end-center-control'); B=C/'centered_fresh_reference_gate'; BE=B/'fresh_gate_02'; BO=BE/'objects'
E=W/'evidence'; O=E/'objects'; SF=W/'SOURCE_FREEZE.json'
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
T=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as f:
  for c in iter(lambda:f.read(1048576),b''):h.update(c)
 return h.hexdigest()
read=lambda p:json.loads(Path(p).read_text())
assert not E.exists(),'Every attempt must be preserved'
E.mkdir();O.mkdir();(E/'logs').mkdir()
save=lambda n,v:(E/n).write_text(json.dumps(v,indent=2)+'\n')
controls={};runs=[]
def pin(p,h=None):
 p=Path(p).resolve(strict=True)
 if str(p) in controls:
  assert h is None or controls[str(p)]==h,('conflicting lock',p)
  return
 a=sha(p);assert h is None or a==h,('INPUT_DRIFT',str(p),h,a);controls[str(p)]=a

def freeze(root,name,h,rels=None):
 pin(root/name,h);rows=read(root/name)['files']
 rows={r['path']:r for r in rows} if isinstance(rows,list) else rows
 for rel in rels if rels is not None else rows:
  row=rows[rel];pin(root/rel,row['sha256'] if isinstance(row,dict) else row)
 return rows

base={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
base['PYTHONDONTWRITEBYTECODE']='1'
def run(label,src,env,out=None):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=4000000']
 if out:
  out.parent.mkdir(parents=True,exist_ok=True)
  cmd+=['--root='+str(W/'sources'),str(src),'-o',str(out),'-i',str(out.with_suffix('.ilean'))]
 else:cmd+=['--stdin']
 st=time.monotonic();p=subprocess.run(cmd,cwd=W,env=env,input=None if out else src.read_text(),text=True,capture_output=True,timeout=300)
 txt=p.stdout+p.stderr;log=E/'logs'/(label+'.log');log.write_text(txt)
 r={'label':label,'argv':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-st,'source_sha256':sha(src),'object_sha256':sha(out) if out and out.exists() else None,'log_sha256':sha(log),'output_bytes':len(txt.encode()),'warnings':len(re.findall(r'\bwarning:',txt)),'errors':len(re.findall(r'\berror:',txt))}
 runs.append(r);save('runs.json',runs);print(label,p.returncode,len(txt.encode()),round(r['seconds'],2),flush=True)
 assert p.returncode==0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.',txt),txt[-18000:]
 return txt
try:
 N='EndCenterControl';S=W/'sources'/f'{N}.lean';AF=A/'dev/run002/final'
 intake=read(W/'AUTHOR_INTAKE_FREEZE.json');af=intake['files']
 for rel,r in af.items():pin(A/rel,r['sha256'])
 pin(A/'FINAL_FREEZE.json','b37af1a3f54f68ec11057b7bf16ef982905c05e3d31d94cf0db273b6537fce3d')
 pin(A/'ROOT_INTAKE.json','f1f4d55f99a0755efb926da5bb1b241c5db6e6aec25e35a3be9e2d2fb3cad253')
 pin(A/'EVIDENCE_SHA256.tsv','738c67c6665dafa36a1e14ec63d2415dd588435494239b6ed6d15bc180fcf07d')
 pin(AF/'verification.json','53e3a733b4e5899bd1193cb788d4dd7b4467d0d372cab2db9730c7f9f0c0872d')
 av=read(A/'FINAL_FREEZE.json')
 assert av['evidence_index']['sha256']!=sha(A/'EVIDENCE_SHA256.tsv')
 assert sha(A/'EVIDENCE_SHA256.tsv') in ' '.join(read(A/'ROOT_INTAKE.json')['notes'])
 for r in av['large_raw_ledgers_retained_on_disk_not_committed']:pin(A/r['path'],r['sha256'])
 index_count=0
 for line in (A/'EVIDENCE_SHA256.tsv').read_text().splitlines():
  if line.startswith('#') or not line:continue
  h,size,rel=line.split('\t');p=A/rel;pin(p,h);assert p.stat().st_size==int(size);index_count+=1
 bf=freeze(B,'FINAL_FREEZE.json','f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b',[
 'verification.json','fresh_gate_02/verification.json','fresh_gate_02/environment.json','fresh_gate_02/inherited-source-object-pairs.json','fresh_gate_02/fresh-source-object-pairs.json','fresh_gate_02/native-family-bindings.json','fresh_gate_02/hashes-before.json','fresh_gate_02/hashes-after.json'])
 receipt=Path('/Users/zeng/Lean4D-worktrees/integration/coord/milestones/CX-ORIGINAL-CENTER-INTEGRATION/20261018T160741Z/INTEGRATION_POSTCHECK.json')
 pin(receipt);assert read(receipt)['pass'] and read(receipt)['peer_final_sha256']==sha(B/'FINAL_FREEZE.json')
 assert read(BE/'hashes-before.json')==read(BE/'hashes-after.json')
 bank=read(BE/'inherited-source-object-pairs.json')|read(BE/'fresh-source-object-pairs.json')
 assert len(bank)==6376 and N not in bank
 expected=read(AF/'actual-loader.json');expected={m:p for m,p in expected.items() if m!=N}
 ab=read(AF/'bank-source-main-native.json')['modules'];assert set(expected)==set(ab) and len(expected)==5568
 pairs={};families={};aliases={};roles={};suffixes=['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']
 for m,p0 in expected.items():
  r=bank[m];src=Path(r['source']).resolve(strict=True);obj=Path(r['physical_object']).resolve(strict=True)
  selected=BO/Path(*m.split('.')).with_suffix('.olean')
  assert str(selected)==p0 and selected.resolve(strict=True)==obj
  assert ab[m]['source_sha256']==r['source_sha256'] and ab[m]['main_sha256']==r['object_sha256']
  assert str(src)==ab[m]['source'] and str(selected)==ab[m]['main']
  pin(src,r['source_sha256']);pin(obj,r['object_sha256'])
  rf=r.get('family',{});fh={x['physical']:x['sha256'] for x in rf} if isinstance(rf,list) else rf
  fam=[]
  for suf in suffixes:
   p=obj.with_suffix(suf);q=selected.with_suffix(suf)
   if not p.is_file():
    assert not q.exists(),('unexpected alias companion',m,suf)
    continue
   h=r['object_sha256'] if suf=='.olean' else fh.get(str(p))
   assert h is not None,('unbound native companion',m,p)
   assert q.resolve(strict=True)==p;pin(p,h);families[str(p)]=h;aliases[str(q)]=str(p)
   fam.append({'selected':str(q),'physical':str(p),'sha256':h})
  assert len(fam)==ab[m]['family_count']
  role=r.get('role',r.get('inherited_role','ACCEPTED_OLD_PAIR'));roles[role]=roles.get(role,0)+1
  pairs[m]={'source':str(src),'source_sha256':r['source_sha256'],'selected_object':str(selected),'physical_object':str(obj),'object_sha256':r['object_sha256'],'family':fam,'inherited_role':role,'old_not_rebuilt_or_newly_reviewed':True,'provider':str(BE)}
 assert len(families)==33408
 gap=C/'ds006_inherited_rebuild/evidence/fresh-source-object-pairs.json';pin(gap)
 overlap=sorted(set(pairs)&set(read(gap)));assert overlap==[]
 for pref in [O,BO]:
  for suf in suffixes:assert not (pref/(N+suf)).exists()
 pin(S,'ae948aa61ff0511667edcc83c470cf2b997e40e1058e8a2826afd4c76f870a5b');assert S.read_bytes()==(A/S.name).read_bytes()
 pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
 version=subprocess.check_output([str(T),'--version'],env=base,text=True).strip()
 assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
 env=dict(base,LEAN_PATH=os.pathsep.join(map(str,[O,BO])));priorenv=dict(base,LEAN_PATH=str(BO))
 imports=[l for l in S.read_text().splitlines() if l.startswith('import ')]
 prior=E/'PriorLoader.input';prior.write_text('\n'.join(imports)+'''\nimport Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
 reader=E/'AllOwned.input';reader.write_text('''import EndCenterControl
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 let mut stored : Array Name := #[]
 let mut indexed : Array Name := #[]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for idx in [:env.header.moduleNames.size] do
  if env.header.moduleNames[idx]! == `EndCenterControl then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `EndCenterControl then indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Stored/indexed ownership mismatch"
 liftIO <| IO.println s!"COVERAGE\t{stored.size}\t{indexed.size}"
open Set Metric Topology DSEndCenterControl
#check isCompact_complement_image_ball
#check finite_bad_centers
#check exists_lift_coordinates
#check calibration_two_centers
#check calibration_empty_index
#print axioms exists_lift_coordinates
#print axioms calibration_two_centers
example {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
 (u : E4 → M) (hu : Topology.IsOpenEmbedding u)
 (f : ι → ({u 0}ᶜ : Set M))
 (hf : LocallyFinite (fun i => ({f i} : Set ({u 0}ᶜ : Set M))))
 (r : ℝ) (hr : 0 < r) : {i : ι | (f i : M) ∉ u '' ball 0 r}.Finite :=
 finite_bad_centers u hu f hf r hr
example {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
 (u : E4 → M) (hu : Topology.IsOpenEmbedding u)
 (f : ι → ({u 0}ᶜ : Set M)) (hi : Function.Injective f)
 (hf : LocallyFinite (fun i => ({f i} : Set ({u 0}ᶜ : Set M))))
 (R : ℝ) (hR : 0 < R) (hb : ∀ i, (f i : M) ∈ u '' ball 0 R) :
 ∃ q : ι → ({0}ᶜ : Set E4),
   (∀ i, punctureMap u hu (q i) = f i) ∧ Function.Injective q ∧
   LocallyFinite (fun i => ({q i} : Set ({0}ᶜ : Set E4))) ∧
   (∀ i, ‖(q i : E4)‖ < R) ∧
   (∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖(q i : E4)‖}.Finite) :=
 exists_lift_coordinates u hu f hi hf R hR hb
''')
 save('environment.json',{'tool':str(T),'tool_sha256':sha(T),'tool_version':version,'LEAN_PATH':env['LEAN_PATH'],'old_prefix':str(BO),'fresh_modules':[N],'initially_empty_target_prefix':True,'target_absent_in_old_bank':True,'author_or_development_fallback':False,'old_bank_final_sha256':sha(B/'FINAL_FREEZE.json'),'new_reference_builds':0})
 save('source-order.json',[N]);save('inherited-source-object-pairs.json',pairs);save('native-family-bindings.json',families);save('namespace-aliases.json',aliases)
 save('old277-overlap.json',{'actual_overlap':overlap,'uniform_old_library_strict_reaudit_claimed':False})
 for p in [Path(__file__),SF,W/'AUTHOR_INTAKE_FREEZE.json',prior,reader,E/'environment.json',E/'source-order.json',E/'inherited-source-object-pairs.json',E/'native-family-bindings.json',E/'namespace-aliases.json',E/'old277-overlap.json']:pin(p)
 save('hashes-before.json',controls);print('PINNED',len(controls),'old native',len(families),flush=True)
 oldlog=run('accepted-old-loader',prior,priorenv);loaded={}
 for l in oldlog.splitlines():
  assert l.startswith('LOAD\t'),l
  _,m,p=l.split('\t');assert m not in loaded;loaded[m]=p
 assert loaded==expected
 src_log=run('fresh-complete-source',S,env,O/(N+'.olean'))
 assert runs[-1]['warnings']==3 and runs[-1]['errors']==0
 save('source-warning-census.json',{'count':3,'headers':[l for l in src_log.splitlines() if 'warning:' in l],'warnings_suppressed':False})
 fresh_locks={str(p):sha(p) for p in O.rglob('*') if p.is_file() and not p.is_symlink()};save('fresh-native-before-audit.json',fresh_locks)
 audit=run('native-all-owned-and-literal-consumers',reader,env)
 actual={};decl=[];coverage=None
 for l in audit.splitlines():
  if l.startswith('LOAD\t'):
   _,m,p=l.split('\t');assert m not in actual;actual[m]=p
  elif l.startswith('DECL\t'):
   _,n,internal,private,axs=l.split('\t');decl.append({'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
  elif l.startswith('COVERAGE\t'):
   _,a,b=l.split('\t');coverage={'stored':int(a),'indexed':int(b)}
 assert set(actual)==set(pairs)|{N}
 for m,r in pairs.items():assert actual[m]==r['selected_object'] and str(Path(actual[m]).resolve(strict=True))==r['physical_object']
 obj=O/(N+'.olean');assert actual[N]==str(obj) and not obj.is_symlink()
 assert len(decl)==len({d['name'] for d in decl})==coverage['stored']==coverage['indexed']==21
 assert {d['name'] for d in decl}=={d['name'] for d in read(AF/'all-owned.json')}
 assert sum(d['internal'] for d in decl)==5 and not any(d['private'] for d in decl)
 assert sum(not d['internal'] and not d['private'] for d in decl)==16
 for q,p in aliases.items():assert str(Path(q).resolve(strict=True))==p
 fresh_after={p:sha(p) for p in fresh_locks};save('fresh-native-after-audit.json',fresh_after);assert fresh_after==fresh_locks
 after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
 fresh={N:{'source':str(S),'source_sha256':sha(S),'original_source':str(A/S.name),'selected_object':str(obj),'physical_object':str(obj),'object_sha256':sha(obj),'role':'INDEPENDENT_PEER_FRESH_COMPLETE_SOURCE','family':fresh_locks}}
 save('actual-loader.json',actual);save('all-owned.json',decl);save('coverage.json',coverage);save('fresh-source-object-pairs.json',fresh);save('actual-source-object-pairs.json',pairs|fresh)
 v={'status':'DS013_INDEPENDENT_FULL_SOURCE_STRICT_STD3_KERNEL_PASS','at':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':341,'target_object_sha256':sha(obj),'object_matches_author':sha(obj)==av['target_family']['main_sha256'],'fresh_whole_sources':1,'new_reference_builds':0,'all_owned':21,'noninternal_nonprivate':16,'internal_including_private':5,'private':0,'stored_indexed_sets_equal':True,'strict_safety':True,'standard_three_only':True,'source_errors':0,'source_warnings':3,'reader_warnings':runs[-1]['warnings'],'reader_errors':runs[-1]['errors'],'actual_loader':len(actual),'old_selected_modules':len(pairs),'old_roles':roles,'native_family_files':len(families),'controlled_hashes':len(controls),'before_after_fixed':True,'fresh_native_fixed_through_audit':True,'author_regular_artifacts_verified':len(af),'current_author_index_rows_verified':index_count,'historical_index_mismatch_preserved_with_root_qualification':True,'literal_generic_consumers':True,'actual_chart_parametric_Fin2_and_Empty':True,'original_u_f_retained':True,'no_supplied_q_or_properness_or_Newman':True,'actual_old277_overlap':overlap,'author_development_fallback':False,'old_library_rebuilt_or_strictly_reaudited':False,'reviewer_drafted_contract_not_proof':True,'root_integration_claimed':False,'tube_or_S2_claimed':False,'runs':runs}
 save('verification.json',v);print(json.dumps({k:v[k] for k in ['status','all_owned','actual_loader','source_warnings','object_matches_author','controlled_hashes']}),flush=True)
except Exception:
 (E/'failure.txt').write_text(traceback.format_exc());save('failed-runs.json',runs);raise
