"""Independent whole-hole compression review: fresh reference + two complete new sources."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,os,re,subprocess,time,traceback
W=Path(__file__).resolve().parent; C=W.parent
A=C/'original_hole_family_compression'; B=C/'centered_fresh_reference_gate'; BE=B/'fresh_gate_02'; BO=BE/'objects'
E=W/'evidence_02'; O=E/'objects'; SF=W/'SOURCE_FREEZE.json'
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
 af=freeze(A,'FINAL_FREEZE.json','d0ccdcff6d8365b65fae31748a070d78fd78b70da7bfc950723afa63da2a1c74')
 pin(A/'SOURCE_FREEZE.json','78a1199364b56e127ccf3cef9da62c541bfe9f66f3190766f3ed2c31d2139ffe')
 pin(A/'evidence/verification.json','91c7e1c102bbea493cb0793f7ab9a9349b2015b298f577c183a8233963fb42fc')
 bf=freeze(B,'FINAL_FREEZE.json','f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b',[
 'verification.json','fresh_gate_02/verification.json','fresh_gate_02/environment.json','fresh_gate_02/inherited-source-object-pairs.json','fresh_gate_02/fresh-source-object-pairs.json','fresh_gate_02/native-family-bindings.json','fresh_gate_02/hashes-before.json','fresh_gate_02/hashes-after.json'])
 receipt=Path('/Users/zeng/Lean4D-worktrees/integration/coord/milestones/CX-ORIGINAL-CENTER-INTEGRATION/20261018T160741Z/INTEGRATION_POSTCHECK.json')
 pin(receipt);assert read(receipt)['pass'] and read(receipt)['peer_final_sha256']==sha(B/'FINAL_FREEZE.json')
 assert read(BE/'hashes-before.json')==read(BE/'hashes-after.json')
 pin(SF);sf=read(SF);order=sf['source_order'];sources=sf['sources']
 assert order==['DifferentialGeometry.Topology.ClosedBall.RadialCompression','LocalOriginalBallCompression','OriginalHoleFamilyCompression']
 for m,r in sources.items():
  pin(r['source'],r['source_sha256']);pin(r['original_source'],r['source_sha256'])
  assert Path(r['source']).read_bytes()==Path(r['original_source']).read_bytes()
 pin(A/'references/RadialCompression.lean',sources[order[0]]['source_sha256'])
 bank=read(BE/'inherited-source-object-pairs.json')|read(BE/'fresh-source-object-pairs.json')
 assert len(bank)==6376 and not set(order)&set(bank)
 expected=read(A/'evidence/inherited-source-object-pairs.json');assert len(expected)==5573
 pairs={};families={};aliases={};roles={};suffixes=['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']
 for m,ar in expected.items():
  r=bank[m];src=Path(r['source']).resolve(strict=True);obj=Path(r['physical_object']).resolve(strict=True)
  accepted=BO/Path(*m.split('.')).with_suffix('.olean')
  assert accepted.resolve(strict=True)==obj
  selected=O/Path(*m.split('.')).with_suffix('.olean')
  selected.parent.mkdir(parents=True,exist_ok=True)
  for k in ['source_sha256','object_sha256']:assert r[k]==ar[k]
  assert str(src)==ar['source'] and str(obj)==ar['physical_object']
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
   assert accepted.with_suffix(suf).resolve(strict=True)==p
   pin(p,h);q.symlink_to(p);assert q.resolve(strict=True)==p
   families[str(p)]=h;aliases[str(q)]=str(p)
   fam.append({'selected':str(q),'physical':str(p),'sha256':h})
  assert {x['physical']:x['sha256'] for x in fam}=={x['physical']:x['sha256'] for x in ar['family']}
  role=r.get('role',r.get('inherited_role','ACCEPTED_OLD_PAIR'));roles[role]=roles.get(role,0)+1
  pairs[m]={'source':str(src),'source_sha256':r['source_sha256'],'selected_object':str(selected),'physical_object':str(obj),'object_sha256':r['object_sha256'],'family':fam,'inherited_role':role,'old_not_rebuilt_or_newly_reviewed':True,'provider':str(BE)}
 assert len(families)==33429
 gap=C/'ds006_inherited_rebuild/evidence/fresh-source-object-pairs.json';pin(gap)
 overlap=sorted(set(pairs)&set(read(gap)));assert overlap==[]
 for m in order:
  for pref in [O,BO]:
   for suf in suffixes:assert not (pref/Path(*m.split('.')).with_suffix(suf)).exists()
 pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
 version=subprocess.check_output([str(T),'--version'],env=base,text=True).strip()
 assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
 env=dict(base,LEAN_PATH=str(O));priorenv=dict(base,LEAN_PATH=str(O))
 imports=sorted({l for r in sources.values() for l in Path(r['source']).read_text().splitlines() if l.startswith('import ') and l[7:] not in order})
 prior=E/'PriorLoader.input';prior.write_text('\n'.join(imports)+'''\nimport Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
 reader=E/'AllOwned.input';reader.write_text('''import OriginalHoleFamilyCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`DifferentialGeometry.Topology.ClosedBall.RadialCompression, `LocalOriginalBallCompression, `OriginalHoleFamilyCompression]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 let mut stored : Array Name := #[]
 let mut indexed : Array Name := #[]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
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
    liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if targets.contains env.header.moduleNames[i.toNat]! then indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Stored/indexed ownership mismatch"
 liftIO <| IO.println s!"COVERAGE\t{stored.size}\t{indexed.size}"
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
 (∀ i, H (c i 0)=c i 0) ∧
 (∀ i, H '' (c i '' closedBall (0:E4) 2)=c i '' closedBall (0:E4) 2) ∧
 (∀ x, x ∉ ⋃ i, c i '' closedBall (0:E4) 2 → H x=x) :=
 exists_locallyFinite_original_ball_compression c hc hsep hLF W hW hcenter
example {M : Type*} [TopologicalSpace M] [T2Space M] : ∃ H : M ≃ₜ M, ∀ x, H x=x := by
 obtain ⟨H, _, _, _, h⟩ := exists_locallyFinite_original_ball_compression
  (M:=M) (ι:=Empty) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  (locallyFinite_of_finite _) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
 exact ⟨H, fun x => h x (by simp)⟩
example : ∃ H : E4 ≃ₜ E4,
 H '' closedBall (0:E4) 1 ⊆ ball (0:E4) (1/4) ∧ H 0=0 ∧
 (∀ x:E4, 2 < ‖x‖ → H x=x) ∧ H ≠ Homeomorph.refl E4 := by
 obtain ⟨H, hs, hc, ho⟩ := singleton_whole_ball_calibration
 refine ⟨H, hs, hc, ho, ?_⟩
 intro he
 let x : E4 := EuclideanSpace.single 0 (1:ℝ)
 have hn : ‖x‖=1 := by simp [x]
 have hx : x ∈ closedBall (0:E4) 1 := by rw [mem_closedBall_zero_iff, hn]
 have hm := hs (mem_image_of_mem H hx)
 have hbad : (1:ℝ)<1/4 := by simpa [he, hn] using hm
 norm_num at hbad
''')
 save('environment.json',{'tool':str(T),'tool_sha256':sha(T),'tool_version':version,'LEAN_PATH':env['LEAN_PATH'],'old_prefix':str(BO),'fresh_order':order,'fresh_target_prefix_initially_empty':True,'only_hash_bound_old_aliases_added':True,'namespace_prefix_shadowing_resolved':True,'all_fresh_slots_absent_in_old_bank':True,'author_or_development_fallback':False,'old_bank_final_sha256':sha(B/'FINAL_FREEZE.json'),'fresh_new_math_sources':2,'fresh_verbatim_references':1})
 save('source-order.json',order);save('inherited-source-object-pairs.json',pairs);save('native-family-bindings.json',families);save('namespace-aliases.json',aliases)
 save('old277-overlap.json',{'actual_overlap':overlap,'uniform_old_library_strict_reaudit_claimed':False})
 for p in [Path(__file__),SF,prior,reader,E/'environment.json',E/'source-order.json',E/'inherited-source-object-pairs.json',E/'native-family-bindings.json',E/'namespace-aliases.json',E/'old277-overlap.json']:pin(p)
 save('hashes-before.json',controls);print('PINNED',len(controls),'old native',len(families),flush=True)
 oldlog=run('accepted-old-loader',prior,priorenv);loaded={}
 for l in oldlog.splitlines():
  assert l.startswith('LOAD\t'),l
  _,m,p=l.split('\t');assert m not in loaded;loaded[m]=p
 assert loaded=={m:r['selected_object'] for m,r in pairs.items()}
 for m in order:
  txt=run('fresh-'+m,Path(sources[m]['source']),env,O/Path(*m.split('.')).with_suffix('.olean'))
  assert txt=='',('source diagnostic',m,txt)
 fresh_locks={str(p):sha(p) for p in O.rglob('*') if p.is_file() and not p.is_symlink()}
 save('fresh-native-before-audit.json',fresh_locks)
 audit=run('native-all-owned-and-literal-consumers',reader,env)
 actual={};decl=[];coverage=None
 for l in audit.splitlines():
  if l.startswith('LOAD\t'):
   _,m,p=l.split('\t');assert m not in actual;actual[m]=p
  elif l.startswith('DECL\t'):
   _,m,n,internal,private,axs=l.split('\t');decl.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
  elif l.startswith('COVERAGE\t'):
   _,a,b=l.split('\t');coverage={'stored':int(a),'indexed':int(b)}
 assert set(actual)==set(pairs)|set(order)
 for m,r in pairs.items():assert actual[m]==r['selected_object'] and str(Path(actual[m]).resolve(strict=True))==r['physical_object']
 for m in order:assert actual[m]==str(O/Path(*m.split('.')).with_suffix('.olean'))
 assert len(decl)==len({d['name'] for d in decl})==coverage['stored']==coverage['indexed']==20
 assert {d['name'] for d in decl}=={d['name'] for d in read(A/'evidence/all-owned.json')}
 counts={m:sum(d['module']==m for d in decl) for m in order};assert list(counts.values())==[12,5,3]
 assert sum(not d['internal'] and not d['private'] for d in decl)==15
 assert sum(d['internal'] for d in decl)==5 and not any(d['private'] for d in decl)
 for q,p in aliases.items():assert str(Path(q).resolve(strict=True))==p
 fresh_after={p:sha(p) for p in fresh_locks};save('fresh-native-after-audit.json',fresh_after);assert fresh_after==fresh_locks
 after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
 fresh={}
 for m,r in sources.items():
  obj=O/Path(*m.split('.')).with_suffix('.olean')
  fresh[m]={'source':r['source'],'source_sha256':r['source_sha256'],'original_source':r['original_source'],'selected_object':str(obj),'physical_object':str(obj),'object_sha256':sha(obj),'role':r['role'],'family':{p:h for p,h in fresh_locks.items() if Path(p).parent==obj.parent and Path(p).name.startswith(obj.stem+'.')}}
 authorfp=read(A/'evidence/fresh-source-object-pairs.json');matches={m:r['object_sha256']==authorfp[m]['object_sha256'] for m,r in fresh.items()}
 save('actual-loader.json',actual);save('all-owned.json',decl);save('coverage.json',coverage);save('fresh-source-object-pairs.json',fresh);save('actual-source-object-pairs.json',pairs|fresh)
 v={'status':'INDEPENDENT_WHOLE_ORIGINAL_HOLE_COMPRESSION_SEMANTIC_PENDING_KERNEL_PASS','at':datetime.now(timezone.utc).isoformat(),'fresh_whole_sources':3,'fresh_original_reference':1,'fresh_new_author_sources':2,'all_owned':20,'per_module':counts,'new_author_owned':8,'reference_owned':12,'public':15,'internal_including_private':5,'private':0,'stored_indexed_sets_equal':True,'strict_safety':True,'standard_three_only':True,'source_zero_diagnostics':True,'reader_zero_diagnostics':runs[-1]['warnings']==runs[-1]['errors']==0,'actual_loader':len(actual),'old_selected_modules':len(pairs),'old_roles':roles,'native_family_files':len(families),'controlled_hashes':len(controls),'before_after_fixed':True,'fresh_native_fixed_through_audit':True,'author_regular_artifacts_verified':len(af),'fresh_object_matches_author':matches,'literal_generic_and_Empty_consumers':True,'whole_original_closed_unit_ball_nonidentity_consumer':True,'original_centers_fixed':True,'original_closed_carriers_preserved':True,'outside_original_union_fixed':True,'actual_old277_overlap':overlap,'author_development_fallback':False,'old_library_rebuilt_or_strictly_reaudited':False,'root_integration_claimed':False,'whole_hole_omission_or_S2_claimed':False,'runs':runs}
 save('verification.json',v);print(json.dumps({k:v[k] for k in ['status','all_owned','actual_loader','source_zero_diagnostics','fresh_object_matches_author','controlled_hashes']}),flush=True)
except Exception:
 (E/'failure.txt').write_text(traceback.format_exc());save('failed-runs.json',runs);raise
