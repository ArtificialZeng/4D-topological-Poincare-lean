"""Independent fresh2 gate; root source plus one VERBATIM accepted reference, no author fallback."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback
W=Path(__file__).resolve().parent
P=W.parent/'centered_fresh_reference_gate'; PE=P/'fresh_gate_02'; PO=PE/'objects'
E=W/'evidence'; O=E/'objects'; N='CountableRadialSelection'; S=W/'sources'/(N+'.lean'); D=W/'sources'/'SegmentAvoidance.lean'; FRESH=['SegmentAvoidance',N]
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
 A=W.parent/'countable_radial_selection'
 author_bindings=read(W/'AUTHOR_FROZEN_BINDINGS.json')
 for p,h in author_bindings.items():pin(p,h)
 pin(W/'AUTHOR_FROZEN_BINDINGS.json')
 expected_old=read(A/'formal_01/inherited-source-object-pairs.json')
 pin(P/'FINAL_FREEZE.json','f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b')
 pf=read(P/'FINAL_FREEZE.json');pf['files']={r['path']:r for r in pf['files']} if isinstance(pf['files'],list) else pf['files']
 for rel in ['verification.json','REPORT.md','fresh_gate_02/environment.json','fresh_gate_02/verification.json','fresh_gate_02/inherited-source-object-pairs.json','fresh_gate_02/fresh-source-object-pairs.json','fresh_gate_02/hashes-before.json','fresh_gate_02/hashes-after.json','fresh_gate_02/native-family-bindings.json']:
  pin(P/rel,pf['files'][rel]['sha256'])
 bank=read(PE/'inherited-source-object-pairs.json');bank.update(read(PE/'fresh-source-object-pairs.json'))
 assert len(bank)==6376 and N not in bank
 ph=read(PE/'hashes-before.json');assert ph==read(PE/'hashes-after.json')
 pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
 pin(S,read(W/'SOURCE_FREEZE.json')['sha256']);pin(D,'2177a8921d41b4e806e44a87cfdeb7d692e863cb2daa55c214eec6e377afde2a');pin(W/'REFERENCE.json')
 version=subprocess.check_output([str(T),'--version'],env=base,text=True).strip()
 assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
 prior=E/'PriorLoader.input'
 prior.write_text(''.join(l+'\n' for l in dict.fromkeys(D.read_text().splitlines()+S.read_text().splitlines()) if l.startswith('import ') and l!='import SegmentAvoidance')+'''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
 discovery=run('old-closure-discovery-only',prior,dict(base,LEAN_PATH=str(PO)))
 loaded={}
 for l in discovery.splitlines():
  assert l.startswith('LOAD\t'),l
  _,m,p=l.split('\t');assert m not in loaded;loaded[m]=p
 assert set(loaded)<=set(bank) and not(set(loaded)&set(FRESH))
 assert set(loaded)==set(expected_old), 'Unexpected or omitted old module'
 pairs={};families={};aliases={};roles={}
 for m,selected in loaded.items():
  r=bank[m];src=Path(r['source']).resolve(strict=True);obj=Path(r['physical_object']).resolve(strict=True)
  expected=PO/Path(*m.split('.')).with_suffix('.olean')
  assert selected==str(expected) and expected.resolve(strict=True)==obj
  assert '/development/'not in str(obj) and '/deepseek/'not in str(obj)
  pin(src,r['source_sha256']);pin(obj,r['object_sha256'])
  rf=r.get('family',{}); fh={x['physical']:x['sha256']for x in rf}if isinstance(rf,list)else rf
  fam=[]
  for suf in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
   p=obj.with_suffix(suf)
   if not p.is_file():continue
   h=r['object_sha256']if suf=='.olean'else fh.get(str(p),ph.get(str(p)))
   if h is None and p.is_relative_to(P):h=pf['files'][str(p.relative_to(P))]['sha256']
   assert h is not None,('unbound companion',m,str(p))
   q=expected.with_suffix(suf);assert q.resolve(strict=True)==p
   pin(p,h);families[str(p)]=h;aliases[str(q)]=str(p);fam.append({'selected':str(q),'physical':str(p),'sha256':h})
  role=r.get('role',r.get('credit','PRIOR_FRESH_SOURCE_OBJECT'));roles[role]=roles.get(role,0)+1
  pairs[m]={'source':str(src),'source_sha256':r['source_sha256'],'selected_object':selected,'physical_object':str(obj),'object_sha256':r['object_sha256'],'family':fam,'inherited_role':role,'prior_ledger':str(PE),'old_not_rebuilt_or_newly_reviewed':True}
 assert pairs==expected_old, 'Independent source/main/families differ from frozen inherited ledger'
 new277=read(W.parent/'ds006_inherited_rebuild/evidence/fresh-source-object-pairs.json')
 overlap=sorted(set(loaded)&set(new277))
 save('fresh277-overlap.json',{'actual_overlap':overlap,'count':len(overlap),'reference_disposition_commit':'06bb278bd2cff40305d0102037e7661876865b5c','claim_uniform_old_strict_profile':False})
 assert all(not (O/(m+'.olean')).exists() and not(PO/(m+'.olean')).exists() for m in FRESH)
 env=dict(base,LEAN_PATH=str(O)+os.pathsep+str(PO))
 save('environment.json',{'tool':str(T),'tool_sha256':sha(T),'tool_version':version,'LEAN_PATH':env['LEAN_PATH'],'fresh_whole_sources':FRESH,'reference_recompiled_verbatim':['SegmentAvoidance'],'initial_target_slot_absent':True,'old_relevant_pairs':len(pairs),'available_frozen_bank':6376,'old_bank_final_sha256':sha(P/'FINAL_FREEZE.json'),'old_roles':roles,'reference_source_recompiles':1,'new_mathematical_source_count':1,'new_reference_mathematics_claimed':False,'live_DS006_development_fallback':False,'actual_fresh277_overlap':overlap})
 save('inherited-source-object-pairs.json',pairs);save('native-family-bindings.json',families);save('namespace-aliases.json',aliases);save('source-order.json',FRESH)
 reader=E/'AllOwned.input'
 reader.write_text('''import CountableRadialSelection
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
  if #[`SegmentAvoidance, `CountableRadialSelection].contains env.header.moduleNames[idx]! then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{env.header.moduleNames[idx]!}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if #[`SegmentAvoidance, `CountableRadialSelection].contains env.header.moduleNames[i.toNat]! then
    indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native declaration coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\\t{stored.size}\\t{indexed.size}"
#check CountableRadialSelection.exists_finite_choice
#print axioms CountableRadialSelection.exists_finite_choice
#check CountableRadialSelection.exists_countable_choices
#print axioms CountableRadialSelection.exists_countable_choices
#check CountableRadialSelection.exists_disjoint_positive_stems
#print axioms CountableRadialSelection.exists_disjoint_positive_stems
#check CountableRadialSelection.exists_small_disjoint_radial_points
#print axioms CountableRadialSelection.exists_small_disjoint_radial_points
''')
 for p in [T,S,Path(__file__),W/'TARGET.md',W/'PROOF_NOTES.md',W/'SOURCE_FREEZE.json',prior,reader,E/'environment.json',E/'inherited-source-object-pairs.json',E/'native-family-bindings.json',E/'namespace-aliases.json',E/'fresh277-overlap.json',E/'source-order.json']:pin(p)
 save('hashes-before.json',controls)
 for m in FRESH:
  txt=run('fresh-complete-'+m,W/'sources'/(m+'.lean'),env,O/(m+'.olean'));assert txt==''
 txt=run('native-all-owned-and-actual-signatures',reader,env);actual={};decl=[];coverage=None
 for l in txt.splitlines():
  if l.startswith('LOAD\t'):
   _,m,p=l.split('\t');assert m not in actual;actual[m]=p
  elif l.startswith('DECL\t'):
   _,m,n,i,p,a=l.split('\t');decl.append({'owner_module':m,'name':n,'internal':i=='true','private':p=='true','axioms':a})
  elif l.startswith('COVERAGE\t'):
   _,s,i=l.split('\t');coverage={'stored':int(s),'indexed':int(i)}
 assert set(actual)==set(pairs)|set(FRESH) and all(actual[m]==str(O/(m+'.olean')) for m in FRESH)
 assert len(decl)==len({d['name']for d in decl})==coverage['stored']==coverage['indexed']
 for m,r in pairs.items():assert actual[m]==r['selected_object']and str(Path(actual[m]).resolve())==r['physical_object']
 for a,p in aliases.items():assert str(Path(a).resolve())==p
 after={p:sha(p)for p in controls};save('hashes-after.json',after);assert after==controls
 save('actual-loader.json',actual);save('all-owned.json',decl);save('coverage.json',coverage)
 obj=O/(N+'.olean');fp={}
 for m in FRESH:
  src=W/'sources'/(m+'.lean'); ob=O/(m+'.olean')
  fp[m]={'source':str(src),'source_sha256':sha(src),'physical_object':str(ob),'selected_object':str(ob),'object_sha256':sha(ob),'role':'NEW_NONAUTHOR_FRESH_TARGET' if m==N else 'VERBATIM_ACCEPTED_REFERENCE_RECOMPILE','family':{str(p):sha(p) for p in O.glob(m+'.*') if p.is_file()}}
 save('fresh-source-object-pairs.json',fp);save('actual-source-object-pairs.json',pairs|fp)
 v={'status':'INDEPENDENT_COUNTABLE_RADIAL_SELECTION_FRESH2_STRICT_STD3_PASS','at':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':len(S.read_text().splitlines()),'target_object_sha256':sha(obj),'fresh_whole_sources':2,'new_owned':sum(d['owner_module']==N for d in decl),'accepted_reference_owned':sum(d['owner_module']=='SegmentAvoidance' for d in decl),'reference_source_recompiles':1,'new_mathematical_source_count':1,'new_reference_mathematics_claimed':False,'source_zero_diagnostics':True,'all_owned':len(decl),'public':sum(not d['internal']and not d['private']for d in decl),'internal_including_private':sum(d['internal']for d in decl),'private':sum(d['private']for d in decl),'all_private_generated_included':True,'stored_indexed_declaration_sets_equal':True,'strict_safety':True,'standard_three_only':True,'actual_loader':len(actual),'old_relevant_loader':len(pairs),'old_bank_roles':roles,'fresh277_overlap':overlap,'native_family_files':len(families),'controlled_hashes':len(controls),'before_after_fixed':True,'no_live_or_development_fallback':True,'actual_infinite_norm_controlled_calibration':True,'independent_review_claimed':True,'root_integration_claimed':False,'global_center_family_or_S2_claimed':False,'runs':runs}
 save('verification.json',v);print(json.dumps({k:v[k]for k in ['status','source_sha256','target_object_sha256','fresh_whole_sources','new_owned','accepted_reference_owned','reference_source_recompiles','all_owned','public','internal_including_private','private','actual_loader','old_relevant_loader','native_family_files','controlled_hashes','before_after_fixed']},indent=2),flush=True)
except BaseException as ex:
 save('failure.json',{'status':'FAILED_ATTEMPT_PRESERVED','exception':repr(ex),'traceback':traceback.format_exc()});raise
