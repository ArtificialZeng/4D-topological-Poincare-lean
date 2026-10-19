"""Fresh original reference + two complete new sources; no development object input."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,os,re,subprocess,time,traceback
W=Path(__file__).resolve().parent
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
C=W.parent.parent.parent
B=C/'research/git_codex/centered_fresh_reference_gate'
P=B/'fresh_gate_02'; E=W/'evidence'; O=E/'objects'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
assert not E.exists(),'Preserve the old attempt; change evidence directory explicitly.'
O.mkdir(parents=True);(E/'logs').mkdir()
save=lambda n,v:(E/n).write_text(json.dumps(v,indent=2)+'\n')
controls={};aliases={};runs=[]
def pin(p,h=None):
 p=Path(p).resolve(strict=True);s=sha(p)
 assert h is None or s==h,('INPUT_DRIFT',str(p),s,h)
 assert str(p) not in controls or controls[str(p)]==s
 controls[str(p)]=s
T=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
base={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
base['PYTHONDONTWRITEBYTECODE']='1'
def run(label,source,env,out=None,root=None):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=4000000']
 if out:
  out.parent.mkdir(parents=True,exist_ok=True)
  cmd+=['--root='+str(root),str(source),'-o',str(out),'-i',str(out.with_suffix('.ilean'))]
 else:cmd+=['--stdin']
 t=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=None if out else source.read_text(),text=True,capture_output=True,timeout=300)
 txt=r.stdout+r.stderr;log=E/'logs'/(label+'.log');log.write_text(txt)
 runs.append({'label':label,'argv':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-t,'source_sha256':sha(source),'object_sha256':sha(out) if out and out.exists() else None,'log_sha256':sha(log),'output_bytes':len(txt.encode())})
 save('runs.json',runs);print(label,r.returncode,len(txt.encode()),round(runs[-1]['seconds'],2),flush=True)
 assert r.returncode==0 and not re.search(r'error:|declaration uses .sorry.|sorryAx',txt),txt[-14000:]
 return txt
try:
 pin(Path(__file__));pin(W/'SOURCE_FREEZE.json');sf=read(W/'SOURCE_FREEZE.json');order=sf['source_order']
 assert order==['DifferentialGeometry.Topology.ClosedBall.RadialCompression','LocalOriginalBallCompression','OriginalHoleFamilyCompression']
 for m in order:
  r=sf['sources'][m];pin(r['source'],r['source_sha256'])
  if r.get('verbatim_snapshot'):pin(r['verbatim_snapshot'],r['source_sha256'])
 pin(W/'TARGET.md');pin(W/'PROOF_NOTES.md');pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
 version=subprocess.check_output([str(T),'--version'],env=base,text=True).strip();assert 'version 4.35.0,' in version
 priorfreeze=B/'FINAL_FREEZE.json';pin(priorfreeze,'f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b')
 f=read(priorfreeze)['files']; f={r['path']:r for r in f} if isinstance(f,list) else f
 for rel,r in f.items():pin(B/rel,r['sha256'] if isinstance(r,dict) else r)
 bank={}
 for rel in ['inherited-source-object-pairs.json','fresh-source-object-pairs.json']:
  p=P/rel;pin(p);bank.update(read(p))
 fallback={}
 for rel in ['native-family-bindings.json','hashes-before.json','hashes-after.json']:
  p=P/rel;pin(p);fallback.update(read(p))
 prior=E/'PriorLoader.input';prior.write_text('''import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension
import DifferentialGeometry.Topology.ClosedCover
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
 txt=run('accepted-old-closure-discovery',prior,dict(base,LEAN_PATH=str(P/'objects')))
 loaded={}
 for line in txt.splitlines():
  assert line.startswith('LOAD\t'),line
  _,m,p=line.split('\t');assert m not in loaded;loaded[m]=p
 assert set(loaded)<=set(bank) and not set(loaded)&set(order)
 pairs={};families={};suffixes=['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']
 for m,p in loaded.items():
  r=bank[m];src=Path(r['source']).resolve(strict=True);obj=Path(r['physical_object']).resolve(strict=True)
  expected=P/'objects'/Path(*m.split('.')).with_suffix('.olean')
  assert p==str(expected) and expected.resolve(strict=True)==obj,('WRONG_SELECTION',m,p)
  pin(src,r['source_sha256']);pin(obj,r['object_sha256'])
  q=O/Path(*m.split('.')).with_suffix('.olean');q.parent.mkdir(parents=True,exist_ok=True)
  rf=r.get('family',{});fh={x['physical']:x['sha256'] for x in rf} if isinstance(rf,list) else rf
  fam=[]
  for suf in suffixes:
   physical=obj.with_suffix(suf)
   if not physical.is_file():continue
   h=r['object_sha256'] if suf=='.olean' else fh.get(str(physical),fallback.get(str(physical)))
   assert h is not None,('UNBOUND_NATIVE_COMPANION',m,str(physical))
   pin(physical,h);alias=q.with_suffix(suf);alias.symlink_to(physical)
   aliases[str(alias)]=str(physical);families[str(physical)]=h
   fam.append({'selected':str(alias),'physical':str(physical),'sha256':h})
  pairs[m]={'source':str(src),'source_sha256':r['source_sha256'],'physical_object':str(obj),'object_sha256':r['object_sha256'],'selected_object':str(q),'family':fam,'role':'EXACT_ROOT_ACCEPTED_CENTERED_BANK_READONLY_NOT_REBUILT'}
 env=dict(base,LEAN_PATH=str(O))
 save('environment.json',{'tool':str(T),'tool_version':version,'tool_sha256':sha(T),'LEAN_PATH':str(O),'fresh_order':order,'old_bank':str(P/'objects'),'only_namespace_alias_bank':True,'fresh_target_slots_initially_absent':True,'development_or_author_target_fallback':False,'fresh_reference_count':1,'fresh_new_math_sources':2})
 save('source-order.json',order);save('inherited-source-object-pairs.json',pairs);save('native-family-bindings.json',families);save('namespace-aliases.json',aliases)
 reader=E/'AllOwned.input'
 reader.write_text('''import OriginalHoleFamilyCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`DifferentialGeometry.Topology.ClosedBall.RadialCompression, `LocalOriginalBallCompression, `OriginalHoleFamilyCompression]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 let mut stored : Array Name := #[]
 let mut indexed : Array Name := #[]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for idx in [:env.header.moduleNames.size] do
  let m := env.header.moduleNames[idx]!
  if targets.contains m then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if targets.contains env.header.moduleNames[i.toNat]! then indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native declaration coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\\t{stored.size}\\t{indexed.size}"
open Set Metric Topology OriginalHoleFamilyCompression
#check exists_local_original_ball_compression
#check exists_locallyFinite_original_ball_compression
#print axioms exists_locallyFinite_original_ball_compression
example {M ι : Type*} [TopologicalSpace M] [T2Space M]
 (c : ι → OpenPartialHomeomorph E4 M)
 (hc : ∀ i, closedBall (0:E4) 2 ⊆ (c i).source)
 (hsep : Pairwise (fun i j => Disjoint (c i '' closedBall (0:E4) 2) (c j '' closedBall (0:E4) 2)))
 (hLF : LocallyFinite (fun i => c i '' closedBall (0:E4) 2))
 (W : ι → Set M) (hW : ∀ i, IsOpen (W i)) (hcenter : ∀ i, c i 0 ∈ W i) :
 ∃ H : M ≃ₜ M, (∀ i, H '' (c i '' closedBall (0:E4) 1) ⊆ W i) ∧
 (∀ i, H (c i 0)=c i 0) ∧ (∀ i, H '' (c i '' closedBall (0:E4) 2)=c i '' closedBall (0:E4) 2) ∧
 (∀ x, x ∉ ⋃ i, c i '' closedBall (0:E4) 2 → H x=x) :=
 exists_locallyFinite_original_ball_compression c hc hsep hLF W hW hcenter
example {M : Type*} [TopologicalSpace M] [T2Space M] : ∃ H : M ≃ₜ M, ∀ x, H x=x := by
 obtain ⟨H, _, _, _, he⟩ := exists_locallyFinite_original_ball_compression
  (M:=M) (ι:=Empty) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  (locallyFinite_of_finite _) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
 exact ⟨H, fun x => he x (by simp)⟩
example : ∃ H : E4 ≃ₜ E4, H 0=0 ∧ H ≠ Homeomorph.refl E4 := by
 obtain ⟨H, hs, hc, _⟩ := singleton_whole_ball_calibration
 refine ⟨H, hc, ?_⟩
 intro h
 let x : E4 := EuclideanSpace.single 0 (1:ℝ)
 have hn : ‖x‖ = 1 := by simp [x]
 have hx : x ∈ closedBall (0:E4) 1 := by rw [mem_closedBall_zero_iff, hn]
 have hb := hs (mem_image_of_mem H hx)
 have hbad : (1:ℝ) < 1/4 := by simpa [h, hn] using hb
 norm_num at hbad
''')
 for p in [prior,reader,E/'environment.json',E/'source-order.json',E/'inherited-source-object-pairs.json',E/'native-family-bindings.json',E/'namespace-aliases.json']:pin(p)
 save('hashes-before.json',controls)
 for m in order:
  assert not (O/Path(*m.split('.')).with_suffix('.olean')).exists()
  r=sf['sources'][m];txt=run('fresh-'+m,Path(r['source']),env,O/Path(*m.split('.')).with_suffix('.olean'),Path(r['lean_root']))
  assert txt=='',('FRESH_SOURCE_DIAGNOSTIC',m,txt)
 fresh_locks={str(p):sha(p) for m in order for p in (O/Path(*m.split('.'))).parent.glob(m.split('.')[-1]+'.*') if p.is_file() and not p.is_symlink()}
 save('fresh-native-hashes-before-audit.json',fresh_locks)
 txt=run('native-all-owned-and-original-consumers',reader,env);assert not re.search(r'warning:',txt)
 actual={};decl=[];coverage=None
 for line in txt.splitlines():
  if line.startswith('LOAD\t'):
   _,m,p=line.split('\t');assert m not in actual;actual[m]=p
  elif line.startswith('DECL\t'):
   _,m,n,internal,private,axs=line.split('\t');decl.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
  elif line.startswith('COVERAGE\t'):
   _,a,b=line.split('\t');coverage={'stored':int(a),'indexed':int(b)}
 assert set(actual)==set(pairs)|set(order),('ACTUAL_LOADER_DELTA',set(actual)-set(pairs)-set(order))
 for m,r in pairs.items():assert actual[m]==r['selected_object'] and Path(actual[m]).resolve()==Path(r['physical_object'])
 for m in order:assert actual[m]==str(O/Path(*m.split('.')).with_suffix('.olean'))
 assert len(decl)==len({d['name'] for d in decl})==coverage['stored']==coverage['indexed']
 for p,q in aliases.items():assert str(Path(p).resolve(strict=True))==q
 fresh_after={p:sha(p) for p in fresh_locks};save('fresh-native-hashes-after-audit.json',fresh_after);assert fresh_locks==fresh_after
 after={p:sha(p) for p in controls};save('hashes-after.json',after);assert controls==after
 save('actual-loader.json',actual);save('all-owned.json',decl);save('coverage.json',coverage)
 fresh={m:{'source':sf['sources'][m]['source'],'source_sha256':sf['sources'][m]['source_sha256'],'physical_object':str(O/Path(*m.split('.')).with_suffix('.olean')),'selected_object':str(O/Path(*m.split('.')).with_suffix('.olean')),'object_sha256':sha(O/Path(*m.split('.')).with_suffix('.olean')),'role':sf['sources'][m]['role'],'family':{p:h for p,h in fresh_locks.items() if Path(p).name.startswith(m.split('.')[-1]+'.')}} for m in order}
 save('fresh-source-object-pairs.json',fresh);save('actual-source-object-pairs.json',pairs|fresh)
 unresolved=read(C/'research/git_codex/puncture_centered_tube_peer/UNRESOLVED277.json')['rows'];overlap=sorted(set(pairs)&set(unresolved))
 save('inherited277-overlap.json',{'actual_modules':overlap,'count':len(overlap),'old_disposition':'Root-accepted reference-production disposition06bb278b; no blanket old strict-safety or fresh-rebuild claim.'})
 result={'status':'AUTHOR_COMPLETE_WHOLE_ORIGINAL_HOLE_COMPRESSION_FRESH3_STRICT_STD3_PASS','at':datetime.now(timezone.utc).isoformat(),'fresh_reference':1,'fresh_new_sources':2,'all_owned':len(decl),'per_module':{m:sum(d['module']==m for d in decl) for m in order},'public':sum(not d['internal'] and not d['private'] for d in decl),'private':sum(d['private'] for d in decl),'internal_including_private':sum(d['internal'] for d in decl),'all_private_generated_included':True,'stored_indexed_equal':True,'strict_safety_fresh':True,'standard_three_only_fresh':True,'fresh_whole_zero_diagnostics':True,'actual_loader':len(actual),'old_modules':len(pairs),'controlled_hashes':len(controls),'native_family_files':len(families),'source_main_native_families_before_after_fixed':True,'no_development_or_author_target_fallback':True,'whole_original_closedball1_preserved_as_input':True,'whole_carrier_preserved':True,'literal_generic_consumer':True,'actual_empty_and_nonidentity_singleton_consumer':True,'old277_overlap':len(overlap),'old_library_not_reaudited_or_rebuilt':True,'no_git_or_shared_state_changes':True}
 save('verification.json',result);print(json.dumps(result,indent=2),flush=True)
except BaseException:
 (E/'FAILURE.txt').write_text(traceback.format_exc());save('verification.json',{'status':'FAIL_PRESERVED','runs':runs});raise
