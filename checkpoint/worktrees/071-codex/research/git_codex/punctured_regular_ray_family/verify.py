"""AUTHOR whole-source gate; exact inherited bank, no live or development fallback."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback
W=Path(__file__).resolve().parent
P=W.parent/'pure_end_corridor_consumer'; PE=P/'formal_01'; PO=PE/'old_objects'
Q=W.parent/'punctured_radial_stem_family'; QE=Q/'formal_01'
PREFIX=os.pathsep.join(map(str,[PE/'objects',QE/'objects',PO]))
E=W/'formal_01'; O=E/'objects'; N='PuncturedRegularRayFamily'; S=W/'sources'/(N+'.lean')
B=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
T=B/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not E.exists(), 'Preserve every formal attempt'
E.mkdir(); O.mkdir(); (E/'logs').mkdir()
save=lambda n,v:(E/n).write_text(json.dumps(v,indent=2)+'\n')
controls={}; runs=[]
def pin(p,h=None):
 p=Path(p).resolve(strict=True)
 if str(p) in controls:
  assert h is None or controls[str(p)]==h,('conflicting pin',p); return
 actual=sha(p); assert h is None or actual==h,('input drift',str(p),h,actual); controls[str(p)]=actual
base={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
base['PYTHONDONTWRITEBYTECODE']='1'
def run(label,p,env,out=None):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=4000000']
 cmd+=['--root='+str(W/'sources'),str(p),'-o',str(out),'-i',str(out.with_suffix('.ilean'))] if out else ['--stdin']
 start=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=None if out else p.read_text(),text=True,capture_output=True,timeout=300)
 txt=r.stdout+r.stderr; log=E/'logs'/(label+'.log');log.write_text(txt)
 row={'label':label,'argv':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-start,'source_sha256':sha(p),'object_sha256':sha(out)if out and out.exists()else None,'log_sha256':sha(log),'output_bytes':len(txt.encode()),'warning_headers':len(re.findall(r'\bwarning:',txt))}
 runs.append(row);save('runs.json',runs);print(label,r.returncode,len(txt.encode()),round(row['seconds'],2),flush=True)
 assert r.returncode==0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.',txt),txt[-16000:]
 return txt
try:
 parent_specs=[(P,'495e21527dc7b27a431d9bfffb71ad2b961a5ff4dcef9af3828a002cd4684d6a'),(Q,'b783975edc81d13bc80e77dcc2bf3eca4af00e2dc462ea7bd95b39a6dd16ea05')]
 for parent,h in parent_specs:
  pin(parent/'FINAL_FREEZE.json',h);pf=read(parent/'FINAL_FREEZE.json')['files']
  for rel in ['verification.json','REPORT.md','formal_01/environment.json','formal_01/verification.json','formal_01/actual-source-object-pairs.json','formal_01/hashes-before.json','formal_01/hashes-after.json','formal_01/native-family-bindings.json']:
   pin(parent/rel,pf[rel]['sha256'])
  assert read(parent/'formal_01/hashes-before.json')==read(parent/'formal_01/hashes-after.json')
 bank=read(PE/'actual-source-object-pairs.json');second=read(QE/'actual-source-object-pairs.json');diff=[]
 for n in set(bank)&set(second):
  a,b=bank[n],second[n]
  assert a['source_sha256']==b['source_sha256']
  if a['object_sha256']!=b['object_sha256']:diff.append({'module':n,'source_sha256':a['source_sha256'],'selected_single_corridor_object':a['object_sha256'],'stem_parent_object':b['object_sha256']})
 assert {d['module']for d in diff}=={'Mathlib.Topology.Compactness.CompactlyCoherentSpace'}
 for n in set(second)-set(bank):bank[n]=second[n]
 assert len(bank)==5597 and N not in bank
 ph=read(PE/'hashes-before.json')|read(QE/'hashes-before.json')
 save('dependency-bank-comparison.json',{'common_source_equal':True,'same_source_object_differences':diff,'selected_reference':'exact independent cusp-peer object already bound by single-corridor bank','prerequisites_are_frozen_AUTHOR_not_newly_peer_or_root_accepted':True})
 pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
 pin(S,read(W/'SOURCE_FREEZE.json')['sha256'])
 version=subprocess.check_output([str(T),'--version'],env=base,text=True).strip()
 assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
 prior=E/'PriorLoader.input'
 prior.write_text(''.join(l+'\n'for l in S.read_text().splitlines()if l.startswith('import '))+'''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
 discovery=run('old-closure-discovery-only',prior,dict(base,LEAN_PATH=PREFIX))
 loaded={}
 for l in discovery.splitlines():
  assert l.startswith('LOAD\t'),l
  _,m,p=l.split('\t');assert m not in loaded;loaded[m]=p
 assert set(loaded)<=set(bank) and N not in loaded
 pairs={};families={};aliases={};roles={}
 for m,selected in loaded.items():
  r=bank[m];src=Path(r['source']).resolve(strict=True);obj=Path(r['physical_object']).resolve(strict=True)
  rel=Path(*m.split('.')).with_suffix('.olean')
  candidates=[p/rel for p in [PE/'objects',QE/'objects',PO]]
  expected=next(p for p in candidates if p.is_file())
  assert selected==str(expected) and expected.resolve(strict=True)==obj
  assert '/development/'not in str(obj) and '/deepseek/'not in str(obj)
  pin(src,r['source_sha256']);pin(obj,r['object_sha256'])
  rf=r.get('family',{}); fh={x['physical']:x['sha256']for x in rf}if isinstance(rf,list)else rf
  fam=[]
  for suf in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
   p=obj.with_suffix(suf)
   if not p.is_file():continue
   h=r['object_sha256']if suf=='.olean'else fh.get(str(p),ph.get(str(p)))
   assert h is not None,('missing explicit old family hash',m,str(p))
   assert h is not None,('unbound companion',m,str(p))
   q=expected.with_suffix(suf);assert q.resolve(strict=True)==p
   pin(p,h);families[str(p)]=h;aliases[str(q)]=str(p);fam.append({'selected':str(q),'physical':str(p),'sha256':h})
  role='FROZEN_AUTHOR_PREREQUISITE_PENDING_REVIEW' if m in ['PureEndCorridor','PuncturedRadialStemFamily'] else r.get('inherited_role',r.get('role','PRIOR_ACCEPTED_FROZEN_PAIR'));roles[role]=roles.get(role,0)+1
  pairs[m]={'source':str(src),'source_sha256':r['source_sha256'],'selected_object':selected,'physical_object':str(obj),'object_sha256':r['object_sha256'],'family':fam,'inherited_role':role,'prior_ledger':str(PE),'old_not_rebuilt_or_newly_reviewed':True}
 new277=read(W.parent/'ds006_inherited_rebuild/evidence/fresh-source-object-pairs.json')
 overlap=sorted(set(loaded)&set(new277))
 save('fresh277-overlap.json',{'actual_overlap':overlap,'count':len(overlap),'reference_disposition_commit':'06bb278bd2cff40305d0102037e7661876865b5c','claim_uniform_old_strict_profile':False})
 assert not (O/(N+'.olean')).exists()and not(PO/(N+'.olean')).exists()
 env=dict(base,LEAN_PATH=str(O)+os.pathsep+PREFIX)
 save('environment.json',{'tool':str(T),'tool_sha256':sha(T),'tool_version':version,'LEAN_PATH':env['LEAN_PATH'],'fresh_whole_sources':[N],'initial_target_slot_absent':True,'old_relevant_pairs':len(pairs),'available_exact_prior_closure_union':len(bank),'single_corridor_final_sha256':sha(P/'FINAL_FREEZE.json'),'stem_family_final_sha256':sha(Q/'FINAL_FREEZE.json'),'prerequisites_independent_root_acceptance_not_claimed':True,'old_roles':roles,'new_reference_builds':0,'live_DS006_development_fallback':False,'actual_fresh277_overlap':overlap})
 save('inherited-source-object-pairs.json',pairs);save('native-family-bindings.json',families);save('namespace-aliases.json',aliases);save('source-order.json',[N])
 reader=E/'AllOwned.input'
 reader.write_text('''import PuncturedRegularRayFamily
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 let mut stored : Array Name := #[]
 let mut indexed : Array Name := #[]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for idx in [:env.header.moduleNames.size] do
  if env.header.moduleNames[idx]! == `PuncturedRegularRayFamily then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `PuncturedRegularRayFamily then
    indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native declaration coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\\t{stored.size}\\t{indexed.size}"
#check PuncturedRegularRayFamily.exists_regular_ray_family
#check PuncturedRegularRayFamily.exists_anchored_family
#check PuncturedRegularRayFamily.infinite_calibration
#print axioms PuncturedRegularRayFamily.exists_regular_ray_family
#print axioms PuncturedRegularRayFamily.exists_anchored_family
#print axioms PuncturedRegularRayFamily.infinite_calibration
''')
 for p in [T,S,Path(__file__),W/'TARGET.md',W/'PROOF_NOTES.md',W/'SOURCE_FREEZE.json',E/'dependency-bank-comparison.json',prior,reader,E/'environment.json',E/'inherited-source-object-pairs.json',E/'native-family-bindings.json',E/'namespace-aliases.json',E/'fresh277-overlap.json',E/'source-order.json']:pin(p)
 save('hashes-before.json',controls)
 txt=run('fresh-complete-source',S,env,O/(N+'.olean'));assert txt==''
 txt=run('native-all-owned-and-actual-signatures',reader,env);actual={};decl=[];coverage=None
 assert not re.search(r'\bwarning:',txt)
 for l in txt.splitlines():
  if l.startswith('LOAD\t'):
   _,m,p=l.split('\t');assert m not in actual;actual[m]=p
  elif l.startswith('DECL\t'):
   _,n,i,p,a=l.split('\t');decl.append({'name':n,'internal':i=='true','private':p=='true','axioms':a})
  elif l.startswith('COVERAGE\t'):
   _,s,i=l.split('\t');coverage={'stored':int(s),'indexed':int(i)}
 assert set(actual)==set(pairs)|{N} and actual[N]==str(O/(N+'.olean'))
 assert len(decl)==len({d['name']for d in decl})==coverage['stored']==coverage['indexed']
 for m,r in pairs.items():assert actual[m]==r['selected_object']and str(Path(actual[m]).resolve())==r['physical_object']
 for a,p in aliases.items():assert str(Path(a).resolve())==p
 after={p:sha(p)for p in controls};save('hashes-after.json',after);assert after==controls
 save('actual-loader.json',actual);save('all-owned.json',decl);save('coverage.json',coverage)
 obj=O/(N+'.olean');fp={N:{'source':str(S),'source_sha256':sha(S),'physical_object':str(obj),'selected_object':str(obj),'object_sha256':sha(obj),'role':'AUTHOR_FRESH_COMPLETE_SOURCE','family':{str(p):sha(p)for p in O.glob(N+'.*')if p.is_file()}}}
 save('fresh-source-object-pairs.json',fp);save('actual-source-object-pairs.json',pairs|fp)
 v={'status':'AUTHOR_PUNCTURED_REGULAR_RAY_FAMILY_FRESH_STRICT_STD3_PASS','at':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':len(S.read_text().splitlines()),'target_object_sha256':sha(obj),'fresh_whole_sources':1,'new_reference_builds':0,'source_zero_diagnostics':True,'all_owned':len(decl),'public':sum(not d['internal']and not d['private']for d in decl),'internal_including_private':sum(d['internal']for d in decl),'private':sum(d['private']for d in decl),'all_private_generated_included':True,'stored_indexed_declaration_sets_equal':True,'strict_safety':True,'standard_three_only':True,'actual_loader':len(actual),'old_relevant_loader':len(pairs),'old_bank_roles':roles,'fresh277_overlap':overlap,'native_family_files':len(families),'controlled_hashes':len(controls),'before_after_fixed':True,'no_live_or_development_fallback':True,'actual_infinite_nonempty_calibration':True,'whole_chart_ranges_controlled':True,'literal_anchored_family_produced':True,'author_prerequisite_review_pending':True,'independent_review_claimed':False,'root_integration_claimed':False,'global_center_family_or_S2_claimed':False,'runs':runs}
 save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
except BaseException as ex:
 save('failure.json',{'status':'FAILED_ATTEMPT_PRESERVED','exception':repr(ex),'traceback':traceback.format_exc()});raise
