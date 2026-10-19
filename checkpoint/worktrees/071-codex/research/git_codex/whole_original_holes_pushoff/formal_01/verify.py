"""Fresh8 author gate; frozen3 bodies, exact joint references, no old namespace writes."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time,traceback
F=Path(__file__).resolve().parent;W=F.parent;C=W.parent
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
E=F/'evidence';O=E/'objects';T=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
assert not E.exists(),'Preserve every attempt; never reuse a target prefix.'
O.mkdir(parents=True);(E/'logs').mkdir()
save=lambda n,x:(E/n).write_text(json.dumps(x,indent=2)+'\n')
controls={};aliases={};runs=[]
def pin(p,h=None):
 p=Path(p).resolve(strict=True);a=sha(p)
 assert h is None or a==h,('INPUT_DRIFT',str(p),a,h)
 assert str(p) not in controls or controls[str(p)]==a
 controls[str(p)]=a
 return a
def manifest(root,name,expected):
 p=root/name;pin(p,expected);d=read(p)['files']
 if isinstance(d,list):d={r['path']:r for r in d}
 for rel,r in d.items():pin(root/rel,r['sha256'] if isinstance(r,dict) else r)
base={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
base['PYTHONDONTWRITEBYTECODE']='1'
def run(label,src,env,out=None,root=None):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=4000000']
 if out:
  out.parent.mkdir(parents=True,exist_ok=True)
  cmd+=['--root='+str(root),str(src),'-o',str(out),'-i',str(out.with_suffix('.ilean'))]
 else:cmd+=['--stdin']
 t=time.monotonic();r=subprocess.run(cmd,cwd=F,env=env,input=None if out else src.read_text(),text=True,capture_output=True,timeout=300)
 txt=r.stdout+r.stderr;p=E/'logs'/(label+'.log');p.write_text(txt)
 runs.append({'label':label,'argv':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-t,'source_sha256':sha(src),'object_sha256':sha(out) if out and out.is_file() else None,'log':str(p),'log_sha256':sha(p),'output_bytes':len(txt.encode())});save('runs.json',runs)
 print(label,r.returncode,len(txt.encode()),round(runs[-1]['seconds'],2),flush=True)
 assert r.returncode==0 and not re.search(r'error:|declaration uses .sorry.|sorryAx',txt),txt[-16000:]
 return txt
try:
 pin(__file__);pin(F/'INPUTS.json');cfg=read(F/'INPUTS.json');order=cfg['source_order'];own=cfg['own_new_source_order']
 assert len(order)==8 and len(own)==3 and order[-3:]==own
 pin(W/'SOURCE_FREEZE.json','e9eca20e631d215fc1419f305a5793a032a36d8e744a382fc3d536f2e649875a')
 manifest(W,'DEVELOPMENT_FREEZE.json','525c031e99b4e31cb22aed64a43cf09183c7ec7af3ab626f6ee4451ed915b504')
 for m in order:pin(cfg['sources'][m]['source'],cfg['sources'][m]['source_sha256'])
 pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
 version=subprocess.check_output([str(T),'--version'],env=base,text=True).strip();assert 'version 4.35.0,' in version
 for key in ['old_root_family_peer','joint_bank','wholehole_peer']:
  v=cfg[key];manifest(Path(v['root']),v['manifest'],v['manifest_sha256'])
 dsp=C/'ds016_pushoff_conjugation_peer';manifest(dsp,'FINAL_REVIEW_FREEZE.json','006a9e6aeb45804d7a8a85fadef3c7de53e3be848917238ebc15b4fa6e4cb3df')
 dsf=read(dsp/'SOURCE_FREEZE.json');assert '25c5cd3f811d5153535e83f6b9396efde073a07ed1bf2c35b40bee82b081dc32' in json.dumps(dsf)
 disp=cfg['reference9_root_disposition'];pin(disp['path'],disp['sha256']);rd=read(disp['path'])
 assert rd['status']=='ACCEPT_EXACT_REFERENCE_ONLY_DISPOSITION' and rd['raw_strict_result']=='FAIL_9_PRESERVED'
 for r in rd['exact_recommendation']['entries']:
  pin(r['source'],r['source_sha256']);pin(r['selected_object'],r['object_sha256'])
  for p,h in r['native_family'].items():pin(p,h)
  assert r['compiler_sha256']==sha(T) if 'compiler_sha256' in r else True
 prior=cfg['old_root_family_peer'];bp=Path(prior['root'])/prior['ledger'];pin(bp);bank=read(bp)
 oldprefix=[Path(p) for p in prior['old_prefixes']]
 for m in order:
  for p in oldprefix:assert not (p/Path(*m.split('.')).with_suffix('.olean')).exists(),('TARGET_FALLBACK',m,p)
 imports=set()
 for m in order:
  for line in Path(cfg['sources'][m]['source']).read_text().splitlines():
   if line.startswith('import '):imports.update(line[7:].split())
 imports-=set(order);imports.add('Lean')
 priorreader=E/'PriorLoader.input';priorreader.write_text(''.join('import '+m+'\n' for m in sorted(imports))+'''open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
 txt=run('accepted-prior-loader',priorreader,dict(base,LEAN_PATH=os.pathsep.join(map(str,oldprefix))))
 loaded={}
 for line in txt.splitlines():
  assert line.startswith('LOAD\t'),line
  _,m,p=line.split('\t');assert m not in loaded;loaded[m]=p
 assert set(loaded)<=set(bank) and not set(loaded)&set(order),('UNBOUND_MODULES',set(loaded)-set(bank))
 pairs={};families={};suffixes=['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']
 for m,p in loaded.items():
  r=bank[m];obj=Path(r['physical_object']).resolve(strict=True);src=Path(r['source']).resolve(strict=True)
  assert p==r['selected_object'] and Path(p).resolve(strict=True)==obj,('WRONG_OLD_SELECTION',m,p,r['selected_object'])
  pin(src,r['source_sha256']);pin(obj,r['object_sha256'])
  rf=r.get('family',{});fh={x['physical']:x['sha256'] for x in rf} if isinstance(rf,list) else rf
  q=O/Path(*m.split('.')).with_suffix('.olean');q.parent.mkdir(parents=True,exist_ok=True);fam=[]
  for suf in suffixes:
   physical=obj.with_suffix(suf)
   if not physical.is_file():continue
   h=r['object_sha256'] if suf=='.olean' else fh.get(str(physical))
   assert h is not None,('UNBOUND_NATIVE_FAMILY',m,str(physical))
   pin(physical,h);a=q.with_suffix(suf);a.symlink_to(physical);aliases[str(a)]=str(physical);families[str(physical)]=h
   fam.append({'selected':str(a),'physical':str(physical),'sha256':h})
  pairs[m]={'source':str(src),'source_sha256':r['source_sha256'],'physical_object':str(obj),'object_sha256':r['object_sha256'],'selected_object':str(q),'family':fam,'role':'EXACT_FROZEN_JOINT_AND_ROOT_FAMILY_PEER_READONLY_REUSE','inherited_bank_row_role':r.get('role')}
 env=dict(base,LEAN_PATH=str(O))
 save('environment.json',{'tool':str(T),'tool_version':version,'tool_sha256':sha(T),'LEAN_PATH':str(O),'fresh_order':order,'new_scope_order':own,'fresh_slots_initially_empty':True,'old_bank':prior,'development_or_author_target_object_fallback':False,'reference9_disposition':disp,'historical_reference_strict_FAIL9_preserved':True,'DS016_peer_FINAL':str(dsp/'FINAL_REVIEW_FREEZE.json'),'all_new_owned_strict_no_exceptions':True})
 save('source-order.json',order);save('inherited-source-object-pairs.json',pairs);save('native-family-bindings.json',families);save('namespace-aliases.json',aliases)
 reader=E/'AllOwned.input'
 reader.write_text('import WholeOriginalHolesPushOff\nimport Lean\n'+'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[TARGET_NAMES]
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
'''.replace('TARGET_NAMES',', '.join('`'+m for m in order))+'''open Set Metric Topology
open LashofTubeAssembly LashofTubeAssembly.AnchoredFlatChartFamily
open WholeOriginalHolesPushOff
example {M ι : Type*} [TopologicalSpace M] [T2Space M] [Countable ι]
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ) (hR : 0 < R)
    (q : ι → P0) (hbound : ∀ i, ‖(q i : E4)‖ < R)
    (c : ι → OpenPartialHomeomorph E4 ({u 0}ᶜ : Set M))
    (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source)
    (hsep : Pairwise (fun i j => Disjoint
      (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2)))
    (hLF : LocallyFinite (fun i => c i '' closedBall (0 : E4) 2))
    (hcenter : ∀ i, c i 0 = PunctureClosedMargin.punctureMap u hu (q i)) :
    ∃ Ψ : C(unitInterval × ({u 0}ᶜ : Set M), ({u 0}ᶜ : Set M)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding (fun x => Ψ (t, x))) ∧
      Disjoint (range (fun x => Ψ (1, x))) (⋃ i, c i '' closedBall (0 : E4) 1) :=
  exists_whole_original_holes_pushoff u hu R hR q hbound c hc hsep hLF hcenter
#print axioms WholeOriginalHolesPushOff.exists_whole_original_holes_pushoff
''')
 for p in [priorreader,reader,E/'environment.json',E/'source-order.json',E/'inherited-source-object-pairs.json',E/'native-family-bindings.json',E/'namespace-aliases.json']:pin(p)
 save('hashes-before.json',controls)
 for m in order:
  out=O/Path(*m.split('.')).with_suffix('.olean');assert not out.exists()
  r=cfg['sources'][m];txt=run('fresh-'+m,Path(r['source']),env,out,Path(r['lean_root']))
  assert txt=='',('WHOLE_SOURCE_DIAGNOSTICS',m,txt)
 fresh_locks={}
 for m in order:
  obj=O/Path(*m.split('.')).with_suffix('.olean')
  for suf in suffixes:
   p=obj.with_suffix(suf)
   if p.is_file():assert not p.is_symlink();fresh_locks[str(p)]=sha(p)
 save('fresh-native-before-audit.json',fresh_locks)
 txt=run('native-all-owned-and-literal-original-consumer',reader,env)
 assert not re.search(r'warning:',txt)
 actual={};decl=[];coverage=None
 for line in txt.splitlines():
  if line.startswith('LOAD\t'):
   _,m,p=line.split('\t');assert m not in actual;actual[m]=p
  elif line.startswith('DECL\t'):
   _,m,n,i,p,a=line.split('\t');decl.append({'module':m,'name':n,'internal':i=='true','private':p=='true','axioms':a})
  elif line.startswith('COVERAGE\t'):
   _,a,b=line.split('\t');coverage={'stored':int(a),'indexed':int(b)}
 assert set(actual)==set(pairs)|set(order),('LOADER_DELTA',set(actual)-set(pairs)-set(order))
 for m,r in pairs.items():assert actual[m]==r['selected_object'] and Path(actual[m]).resolve(strict=True)==Path(r['physical_object'])
 for m in order:assert actual[m]==str(O/Path(*m.split('.')).with_suffix('.olean'))
 assert len(decl)==len({d['name'] for d in decl})==coverage['stored']==coverage['indexed']
 for p,q in aliases.items():assert str(Path(p).resolve(strict=True))==q
 afterfresh={p:sha(p) for p in fresh_locks};save('fresh-native-after-audit.json',afterfresh);assert fresh_locks==afterfresh
 after={p:sha(p) for p in controls};save('hashes-after.json',after);assert controls==after
 fresh={}
 for m in order:
  obj=O/Path(*m.split('.')).with_suffix('.olean');r=cfg['sources'][m]
  fam={str(obj.with_suffix(s)):fresh_locks[str(obj.with_suffix(s))] for s in suffixes if str(obj.with_suffix(s)) in fresh_locks}
  fresh[m]={**r,'physical_object':str(obj),'selected_object':str(obj),'object_sha256':sha(obj),'family':fam,'compile_receipt':'runs.json'}
 save('actual-loader.json',actual);save('all-owned.json',decl);save('coverage.json',coverage)
 save('fresh-source-object-pairs.json',fresh);save('actual-source-object-pairs.json',pairs|fresh)
 counts={m:sum(d['module']==m for d in decl) for m in order}
 result={'status':'AUTHOR_WHOLE_ORIGINAL_HOLES_FRESH8_STRICT_STD3_PASS','at':datetime.now(timezone.utc).isoformat(),'fresh_total_sources':8,'fresh_new_scope_sources':3,'fresh_reference_sources':2,'fresh_prior_wholehole_sources':2,'fresh_verbatim_DS016_sources':1,'all_owned':len(decl),'new_scope_owned':sum(counts[m] for m in own),'per_module':counts,'public':sum(not d['internal'] and not d['private'] for d in decl),'private':sum(d['private'] for d in decl),'all_private_generated_included':True,'both_native_enumerations_equal':True,'fresh_whole_zero_diagnostics':True,'strict_safety_fresh_all8':True,'std3_only_fresh_all8':True,'no_fresh_safety_exceptions':True,'actual_loader':len(actual),'old_modules':len(pairs),'controlled_hashes':len(controls),'old_native_family_files':len(families),'source_main_native_before_after_fixed':True,'frozen_source_and_development_manifest_unchanged':True,'no_development_or_author_target_fallback':True,'literal_original_whole_closed_holes_consumer':True,'reference9_exact_root_disposition':disp,'historical_reference_strict_FAIL9_preserved':True,'DS016_nonauthor_peer_final':str(dsp/'FINAL_REVIEW_FREEZE.json'),'new3_nonauthor_review_pending':True,'old_library_not_rebuilt_or_reaudited':True,'no_git_or_shared_state_changes':True}
 save('verification.json',result);print(json.dumps(result,indent=2),flush=True)
except BaseException:
 (E/'FAILURE.txt').write_text(traceback.format_exc());save('verification.json',{'status':'FAIL_PRESERVED','runs':runs});raise
