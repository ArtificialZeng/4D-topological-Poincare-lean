"""INDEPENDENT whole-source gate; adapted mechanical author harness, no author target fallback."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback
W=Path(__file__).resolve().parent
P=W.parent/'centered_fresh_reference_gate'; PE=P/'fresh_gate_02'; PO=PE/'objects'
E=W/'evidence'; O=E/'objects'; N='FinitePointCell'; S=W/'sources'/(N+'.lean')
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
 author_loader=dict(read(W/'author-committed-snapshot/actual-loader.json'))
 assert len(author_loader)==6364 and 'FinitePointCell' in author_loader
 for p in [W/'AUTHOR_COMMITTED_BINDINGS.json',*sorted((W/'author-committed-snapshot').iterdir())]:pin(p)
 accepted=Path('/Users/zeng/Lean4D-worktrees/integration/coord/milestones/CX-ORIGINAL-CENTER-INTEGRATION/L1_ACCEPTED.json')
 pin(accepted)
 accepted_receipt=read(accepted)
 assert accepted_receipt['status']=='SCOPED_INDEPENDENT_REVIEW_AND_ACTUAL_INTEGRATION_ACCEPTED'
 assert accepted_receipt['peer_final_sha256']=='f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b'
 disp_root=W.parent/'reference_generated_recursion_disposition'
 df=read(disp_root/'FINAL_DISPOSITION.json')
 pin(disp_root/'FINAL_DISPOSITION.json')
 pin(disp_root/'DISPOSITION.json',df['disposition_sha256'])
 pin(disp_root/'REPORT.md',df['report_sha256'])
 disposition=read(disp_root/'DISPOSITION.json')
 assert disposition['original_strict_failure_preserved'] and not disposition['original_strict_gate_pass']
 assert disposition['new_authored_target_strict_profile_unchanged'] and len(disposition['exact_companions'])==10
 pin(P/'FINAL_FREEZE.json','f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b')
 pf=read(P/'FINAL_FREEZE.json')
 pf['files']={r['path']:r for r in pf['files']} if isinstance(pf['files'],list) else pf['files']
 for rel in ['verification.json','REPORT.md','fresh_gate_02/environment.json','fresh_gate_02/verification.json','fresh_gate_02/inherited-source-object-pairs.json','fresh_gate_02/fresh-source-object-pairs.json','fresh_gate_02/hashes-before.json','fresh_gate_02/hashes-after.json','fresh_gate_02/native-family-bindings.json']:
  pin(P/rel,pf['files'][rel]['sha256'])
 bank=read(PE/'inherited-source-object-pairs.json');bank.update(read(PE/'fresh-source-object-pairs.json'))
 assert len(bank)==6376 and N not in bank
 ph=read(PE/'hashes-before.json');assert ph==read(PE/'hashes-after.json')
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
 discovery=run('old-closure-discovery-only',prior,dict(base,LEAN_PATH=str(PO)))
 loaded={}
 for l in discovery.splitlines():
  assert l.startswith('LOAD\t'),l
  _,m,p=l.split('\t');assert m not in loaded;loaded[m]=p
 assert set(loaded)<=set(bank) and N not in loaded
 assert set(loaded)==set(author_loader)-{N}, 'Unexpected or omitted old module relative to committed author actual-loader'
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
 ref_root=W.parent/'ds006_inherited_rebuild'
 pin(ref_root/'FINAL_FREEZE.json',disposition['batch_final_sha256'])
 pin(ref_root/'evidence/fresh-source-object-pairs.json',disposition['full277_fresh_pairs_sha256'])
 new277=read(ref_root/'evidence/fresh-source-object-pairs.json')
 overlap=sorted(set(loaded)&set(new277))
 for m in overlap:
  r=pairs[m];p=new277[m]
  assert r['source_sha256']==p['source_sha256'] and r['object_sha256']==p['object_sha256']
  assert r['inherited_role']=='READ_ONLY_FRESH277_EXACT_REFERENCE_DISPOSITION'
 loaded_companions=[x for x in disposition['exact_companions']if x['module']in loaded]
 save('fresh277-overlap.json',{'actual_overlap':overlap,'count':len(overlap),'reference_disposition_commit':'06bb278bd2cff40305d0102037e7661876865b5c','claim_uniform_old_strict_profile':False,'original_strict_fail_preserved':True,'loaded_exact_disposed_companions':loaded_companions,'new_target_strict_profile_unchanged':True})
 assert not (O/(N+'.olean')).exists()and not(PO/(N+'.olean')).exists()
 env=dict(base,LEAN_PATH=str(O)+os.pathsep+str(PO))
 save('environment.json',{'tool':str(T),'tool_sha256':sha(T),'tool_version':version,'LEAN_PATH':env['LEAN_PATH'],'fresh_whole_sources':[N],'initial_target_slot_absent':True,'old_relevant_pairs':len(pairs),'available_frozen_bank':6376,'old_bank_final_sha256':sha(P/'FINAL_FREEZE.json'),'old_roles':roles,'new_reference_builds':0,'live_DS006_development_fallback':False,'actual_fresh277_overlap':overlap})
 save('inherited-source-object-pairs.json',pairs);save('native-family-bindings.json',families);save('namespace-aliases.json',aliases);save('source-order.json',[N])
 reader=E/'AllOwned.input'
 reader.write_text('''import FinitePointCell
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
  if env.header.moduleNames[idx]! == `FinitePointCell then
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
   if env.header.moduleNames[i.toNat]! == `FinitePointCell then
    indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native declaration coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\\t{stored.size}\\t{indexed.size}"
#check DSFinitePointCell.exists_precompact_open_cell_containing_finite
#check DSFinitePointCell.exists_precompact_open_cell_containing_finite_set
#check DSFinitePointCell.twoE0_ne_zero
#check DSFinitePointCell.calibration
#print axioms DSFinitePointCell.exists_precompact_open_cell_containing_finite
#print axioms DSFinitePointCell.exists_precompact_open_cell_containing_finite_set
#print axioms DSFinitePointCell.twoE0_ne_zero
#print axioms DSFinitePointCell.calibration
''')
 for p in [T,S,Path(__file__),W/'TARGET.md',W/'PROOF_NOTES.md',W/'SOURCE_FREEZE.json',prior,reader,E/'environment.json',E/'inherited-source-object-pairs.json',E/'native-family-bindings.json',E/'namespace-aliases.json',E/'fresh277-overlap.json',E/'source-order.json']:pin(p)
 save('hashes-before.json',controls)
 txt=run('fresh-complete-source',S,env,O/(N+'.olean'))
 warning_headers=re.findall(r'^.*?:[0-9]+:[0-9]+: warning:.*$',txt,re.MULTILINE)
 assert len(warning_headers)==3 and all(x in txt for x in ['haveI','dif_pos','Variable name `hu`']), 'Unexpected warning family; preserve and ask root'
 save('source-warning-census.json',{'warnings':3,'source_diag_bytes':len(txt.encode()),'types':{'haveILetI_style':1,'deprecatedName':1,'unusedVariables':1},'headers':warning_headers,'raw_log':'logs/fresh-complete-source.log','raw_log_sha256':sha(E/'logs/fresh-complete-source.log'),'author_source_not_edited':True,'no_linter_disabled':True})
 txt=run('native-all-owned-and-actual-signatures',reader,env);actual={};decl=[];coverage=None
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
 obj=O/(N+'.olean');fp={N:{'source':str(S),'source_sha256':sha(S),'physical_object':str(obj),'selected_object':str(obj),'object_sha256':sha(obj),'role':'INDEPENDENT_FRESH_COMPLETE_SOURCE','family':{str(p):sha(p)for p in O.glob(N+'.*')if p.is_file()}}}
 save('fresh-source-object-pairs.json',fp);save('actual-source-object-pairs.json',pairs|fp)
 v={'status':'INDEPENDENT_DS010_FINITE_POINT_CELL_FRESH_STRICT_STD3_PASS','at':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':len(S.read_text().splitlines()),'target_object_sha256':sha(obj),'fresh_whole_sources':1,'new_reference_builds':0,'source_zero_diagnostics':False,'source_warning_count':3,'source_errors':0,'all_owned':len(decl),'public':sum(not d['internal']and not d['private']for d in decl),'internal_including_private':sum(d['internal']for d in decl),'private':sum(d['private']for d in decl),'all_private_generated_included':True,'stored_indexed_declaration_sets_equal':True,'strict_safety':True,'standard_three_only':True,'actual_loader':len(actual),'old_relevant_loader':len(pairs),'old_bank_roles':roles,'fresh277_overlap':overlap,'native_family_files':len(families),'controlled_hashes':len(controls),'before_after_fixed':True,'no_live_or_development_fallback':True,'actual_nonempty_E4_0_twoE0_calibration':True,'reference277_uniform_strict_pass':False,'reference_production_disposition_commit':'06bb278bd2cff40305d0102037e7661876865b5c','loaded_reference_companions_disposed':len(loaded_companions),'independent_review_claimed':True,'root_integration_claimed':False,'global_center_family_or_S2_claimed':False,'runs':runs}
 save('verification.json',v);print(json.dumps({k:v[k]for k in ['status','source_sha256','source_lines','target_object_sha256','all_owned','public','internal_including_private','private','actual_loader','old_relevant_loader','old_bank_roles','native_family_files','controlled_hashes','before_after_fixed','source_warning_count','loaded_reference_companions_disposed']}|{'fresh277_overlap_count':len(overlap)},indent=2),flush=True)
except BaseException as ex:
 save('failure.json',{'status':'FAILED_ATTEMPT_PRESERVED','exception':repr(ex),'traceback':traceback.format_exc()});raise
