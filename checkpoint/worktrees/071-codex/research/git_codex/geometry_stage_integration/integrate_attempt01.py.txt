import json,hashlib,subprocess,sys,datetime
from pathlib import Path
C=Path('/Users/zeng/Lean4D-worktrees/codex');R=Path('/Users/zeng/Lean4D-worktrees/integration');sys.path.insert(0,str(R/'tools'))
from proof_orchestrator.core import Engine
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def git(*a):return subprocess.check_output(['git',*a],cwd=R,text=True).strip()
def write(p,d):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def commit(paths,msg):
 assert not git('diff','--cached','--name-only')
 subprocess.run(['git','add','-f','--',*paths],cwd=R,check=True)
 subprocess.run(['git','-c','user.name=Codex proof engineer','-c','user.email=codex@local.invalid','commit','-q','-m',msg],cwd=R,check=True)
 return git('rev-parse','HEAD')
e=Engine(R/'coord/orchestrator/config.json')
with e.lock():
 assert not git('status','--porcelain') and not e.state.get('jobs')
 original='e21dcf8048658b2f9c2ac5994b554beb6b9217d3';paths=['research/git_deepseek/DS-010-finite-point-cell/FinitePointCell.lean','research/git_deepseek/DS-010-finite-point-cell/CONTRACT.md']
 for p in paths:
  q=R/p;assert not q.exists();q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(subprocess.check_output(['git','show',original+':'+p],cwd=R))
 assert sha(R/paths[0])=='f8ea6ed0bfc38ccceacf0407708f5cef561903bf901955286d2097d9352a6cd0'
 inp='coord/handoffs/DS-010-exact-source-intake.json';write(R/inp,{'original_source_commit':original,'proof_commit':'1605fe7980869b94b24fed002b620ca62fe9a4cc','author':'DeepSeek','source_copy_verbatim':True,'source_sha256':sha(R/paths[0]),'author_history_preserved_on_branch':'agent/deepseek','no_extra_mathematics_credit_for_copy':True});intake=commit(paths+[inp],'intake: preserve exact DeepSeek DS010 submitted source with original authorship')
 for s in ['76301bfbf93a561bfb0df7a0253e98402d0501fb','22948e56558143318ea00ff4845f3b7c6a047afd','1a5094f73ef11c260a6eae44ff0ee743847cb172']:
  subprocess.run(['git','-c','user.name=Codex proof engineer','-c','user.email=codex@local.invalid','cherry-pick',s],cwd=R,check=True,stdout=subprocess.DEVNULL)
 specs=[{'task':'DS-010-INTEGRATION','registry':'DS-010-FINITE-POINT-CELL','scope':'deepseek_ds010_peer','sub':'evidence','freeze':'FINAL_REVIEW_FREEZE.json','fh':'c845ead1749dae1e31bbed7757af976442acb008d024609b29533d7461a9484d','module':'FinitePointCell','source':paths[0],'count':29,'proof':'1605fe7980869b94b24fed002b620ca62fe9a4cc','peer':'1a5094f73ef11c260a6eae44ff0ee743847cb172','author':'DeepSeek','old':C/'research/git_codex/centered_fresh_reference_gate/fresh_gate_02/objects','warnings':3},
 {'task':'CX-PURE-END-CORRIDOR-INTEGRATION','registry':'CX-PURE-END-CORRIDOR-CONSUMER','scope':'pure_end_corridor_peer','sub':'formal_02','freeze':'FINAL_REVIEW_FREEZE.json','fh':'edd751a8c2ab8f3e7aeda73e1208c72419148360258c4b4028c8740012a5a38e','module':'PureEndCorridor','source':'research/git_codex/pure_end_corridor_consumer/sources/PureEndCorridor.lean','count':16,'proof':'76301bfbf93a561bfb0df7a0253e98402d0501fb','peer':'22948e56558143318ea00ff4845f3b7c6a047afd','author':'Codex subagent','old':C/'research/git_codex/pure_end_corridor_peer/formal_01/old_objects','warnings':0}]
 for x in specs:
  P=C/'research/git_codex'/x['scope'];B=P/x['sub'];F=P/x['freeze'];assert sha(F)==x['fh'];ff=json.loads(F.read_text())['files'];ff=ff if isinstance(ff,list) else [{'path':k,**v} for k,v in ff.items()]
  controls=json.loads((B/'hashes-after.json').read_text())
  for r in ff:controls[str((P/r['path']).resolve())]=r['sha256']
  controls[str(F)]=sha(F)
  for p,h in controls.items():assert sha(p)==h,p
  pairs=json.loads((B/'inherited-source-object-pairs.json').read_text())
  for r in pairs.values():assert str(Path(r['selected_object']).resolve())==r['physical_object'];assert sha(r['physical_object'])==r['object_sha256']
  assert sha(R/x['source'])==json.loads((P/'verification.json').read_text())['source_sha256']
  M=R/'coord/milestones'/x['task'];M.mkdir(exist_ok=False);write(M/'PRIOR_HASH_CONTROLS.json',controls)
  write(M/'environment.json',{'LEAN_PATH':str(x['old']),'scope':'Fresh exact target on actual integration tree; exact independent-peer inherited source/main/native families and unchanged prior controls. DS010 retains exact277 reference-production disposition06bb278b, not a new uniform strict pass; new owned declarations remain strict.'})
  p=subprocess.run(['python3','tools/lean_check.py','--task',x['task'],'--environment',str((M/'environment.json').relative_to(R)),x['source']],cwd=R,text=True,capture_output=True);(M/'driver.log').write_text(p.stdout+p.stderr);print(x['task'],p.returncode,p.stdout,flush=True);assert p.returncode==0
  vp=next(M.glob('*/verification.json'));V=vp.parent;v=json.loads(vp.read_text());assert v['all_owned_count']==x['count'] and v['axiom_audit_exit']==0
  diagnostics='\n'.join(r['diagnostics'] for r in v['runs']);assert diagnostics.count('warning:')==x['warnings'],diagnostics
  loader=dict(json.loads((V/'actual-loader.json').read_text()));assert set(loader)==set(pairs)|{x['module']}
  for n,p in loader.items():
   if n==x['module']:assert Path(p).resolve()==Path(v['objects'])/(n+'.olean')
   else:assert str(Path(p).resolve())==pairs[n]['physical_object'];assert sha(p)==pairs[n]['object_sha256']
  for p,h in controls.items():assert sha(p)==h,p
  post={'pass':True,'loader':len(loader),'all_owned':x['count'],'standard_three_only':True,'warning_headers':x['warnings'],'controls_fixed':len(controls),'old_pairs_exact':len(pairs),'unpaired_old':0,'kernel_receipt_sha256':sha(vp)};write(V/'INTEGRATION_POSTCHECK.json',post)
  receipt={'task':x['registry'],'level':'L1','status':'SCOPED_INDEPENDENT_SEMANTIC_KERNEL_AND_ACTUAL_INTEGRATION_ACCEPTED','proof_author':x['author'],'proof_commit':x['proof'],'latest_source_commit':original if x['author']=='DeepSeek' else x['proof'],'peer_commit':x['peer'],'source_sha256':sha(R/x['source']),'kernel_receipt':str(vp.relative_to(R)),'kernel_receipt_sha256':sha(vp),'peer_final_sha256':sha(F),'all_owned':x['count'],'warnings_preserved':x['warnings'],'allowed_transitive_axioms':['propext','Classical.choice','Quot.sound'],'reference277_disposition_retained':x['author']=='DeepSeek','native_opposite_engineer_scheduler_seal':False,'human_expert_semantic_confirmation':False,'full_original_theorem_proved':False,'utc':datetime.datetime.now(datetime.timezone.utc).isoformat()};write(M/'L1_ACCEPTED.json',receipt)
  selected=[];omitted=[]
  for p in sorted(M.rglob('*')):
   if p.is_file():
    if p.stat().st_size<=262144:selected.append(str(p.relative_to(R)))
    else:omitted.append({'absolute_path':str(p),'bytes':p.stat().st_size,'sha256':sha(p)})
  write(M/'LOCAL_EVIDENCE_INDEX.json',{'preserved_locally':omitted});selected.append(str((M/'LOCAL_EVIDENCE_INDEX.json').relative_to(R)))
  with (R/'.gitignore').open('a') as f:
   for r in omitted:f.write('\n/'+str(Path(r['absolute_path']).relative_to(R))+'\n')
  selected.append('.gitignore');accepted=commit(selected,'integrate: accept '+x['registry']+' after actual exact-source kernel gate')
  e.state['external_reservations'][x['registry']].update({'state':'MERGED','status':'MERGED','proof_accepted':True,'integration_sha':accepted,'milestone':str((M/'L1_ACCEPTED.json').relative_to(R)),'reason':'Exact scoped producer accepted after independent semantic/fresh kernel and actual integration; global original-center family/S2/Poincare remain open.'});e.event('scoped_geometry_producer_accepted',task=x['registry'],integration_sha=accepted);e.save();print('ACCEPTED',x['registry'],accepted,flush=True)
 assert not git('status','--porcelain');print('HEAD',git('rev-parse','HEAD'),flush=True)
