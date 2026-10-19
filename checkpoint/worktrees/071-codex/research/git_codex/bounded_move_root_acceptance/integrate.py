import json,hashlib,subprocess,sys,datetime
from pathlib import Path
R=Path('/Users/zeng/Lean4D-worktrees/integration');C=Path('/Users/zeng/Lean4D-worktrees/codex');sys.path.insert(0,str(R/'tools'))
from proof_orchestrator.core import Engine
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def git(*a):return subprocess.check_output(['git',*a],cwd=R,text=True).strip()
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
e=Engine(R/'coord/orchestrator/config.json')
with e.lock():
 assert not git('status','--porcelain') and not e.state.get('jobs')
 for s in ['80b450634f5137316938445ef879b40d58559690','d720130961bffcbbd0c869dc2114a2b509c3c40f']:
  subprocess.run(['git','-c','user.name=Codex proof engineer','-c','user.email=codex@local.invalid','cherry-pick',s],cwd=R,check=True,stdout=subprocess.DEVNULL)
 P=C/'research/git_codex/bounded_finite_point_move_peer';B=P/'evidence';F=P/'FINAL_REVIEW_FREEZE.json';assert sha(F)=='914e3dbc4510cb8266fe3e857f6928a0b719e70bd432fc2a56bda0c61b25beca'
 controls=json.loads((B/'hashes-after.json').read_text())
 for x in json.loads(F.read_text())['files']:controls[str(P/x['path'])]=x['sha256']
 controls[str(F)]=sha(F)
 pairs=json.loads((B/'inherited-source-object-pairs.json').read_text());assert len(pairs)==4869
 for p,h in controls.items():assert sha(p)==h,p
 for x in pairs.values():assert str(Path(x['selected_object']).resolve())==x['physical_object'];assert sha(x['physical_object'])==x['object_sha256']
 task='CX-BOUNDED-FINITE-MOVE-INTEGRATION';M=R/'coord/milestones'/task;M.mkdir(exist_ok=False)
 write(M/'PRIOR_HASH_CONTROLS.json',controls)
 write(M/'environment.json',{'LEAN_PATH':str(C/'research/git_codex/centered_fresh_reference_gate/fresh_gate_02/objects'),'scope':'Exactly the peer4869 inherited source/main families; actual overlap with rebuilt277 is empty. New target fresh from integration source; strict std3 all-owned audit and fixed prior controls.'})
 source='research/git_codex/bounded_finite_point_move/sources/BoundedFinitePointMove.lean';assert sha(R/source)=='043141dedccc6fffe6dec5ecf12279cad6603a2a3685e654290f983c0f952962'
 pr=subprocess.run(['python3','tools/lean_check.py','--task',task,'--environment',str((M/'environment.json').relative_to(R)),source],cwd=R,text=True,capture_output=True);(M/'driver.log').write_text(pr.stdout+pr.stderr);print(pr.stdout,flush=True);assert pr.returncode==0
 vp=next(M.glob('*/verification.json'));V=vp.parent;v=json.loads(vp.read_text());assert v['all_owned_count']==10 and v['axiom_audit_exit']==0 and not v['runs'][0]['diagnostics']
 loader=dict(json.loads((V/'actual-loader.json').read_text()));assert set(loader)==set(pairs)|{'BoundedFinitePointMove'}
 for n,p in loader.items():
  if n=='BoundedFinitePointMove':assert Path(p).resolve()==Path(v['objects'])/'BoundedFinitePointMove.olean'
  else:assert str(Path(p).resolve())==pairs[n]['physical_object'];assert sha(p)==pairs[n]['object_sha256']
 for p,h in controls.items():assert sha(p)==h,p
 post={'pass':True,'actual_loader':len(loader),'fresh_owned':10,'strict_std3':True,'zero_diagnostics':True,'prior_controls_unchanged':len(controls),'exact_peer_old_paths_and_mains':True,'old4869_rebuilt277_overlap':0,'peer_final_sha256':sha(F),'kernel_receipt_sha256':sha(vp)};write(V/'INTEGRATION_POSTCHECK.json',post)
 receipt={'task':'CX-BOUNDED-FINITE-POINT-MOVE','level':'L1','status':'SCOPED_INDEPENDENT_REVIEW_AND_ACTUAL_INTEGRATION_ACCEPTED','proof_commit':'80b450634f5137316938445ef879b40d58559690','peer_commit':'d720130961bffcbbd0c869dc2114a2b509c3c40f','source_sha256':sha(R/source),'peer_final_sha256':sha(F),'exact_result':'Move original finite injective source configuration to original fresh injective target configuration in one original open E4 ball, fix original finite protected set, and prove compact moved closure strictly within that ball. Actual nonidentity0-to-e fixing-minus-e fixture.','kernel_receipt':str(vp.relative_to(R)),'kernel_receipt_sha256':sha(vp),'postcheck_sha256':sha(V/'INTEGRATION_POSTCHECK.json'),'all_owned':10,'allowed_transitive_axioms':['propext','Classical.choice','Quot.sound'],'prior_controls_unchanged':len(controls),'unpaired_old':0,'human_expert_semantic_confirmation':False,'native_opposite_engineer_scheduler_seal':False,'full_original_theorem_proved':False,'utc':datetime.datetime.now(datetime.timezone.utc).isoformat()};write(M/'L1_ACCEPTED.json',receipt)
 selected=[];omitted=[]
 for p in sorted(M.rglob('*')):
  if p.is_file():
   if p.stat().st_size<=262144:selected.append(str(p.relative_to(R)))
   else:omitted.append({'absolute_path':str(p),'bytes':p.stat().st_size,'sha256':sha(p)})
 write(M/'LOCAL_EVIDENCE_INDEX.json',{'preserved_locally':omitted});selected.append(str((M/'LOCAL_EVIDENCE_INDEX.json').relative_to(R)))
 with (R/'.gitignore').open('a') as f:
  for x in omitted:f.write('\n/'+str(Path(x['absolute_path']).relative_to(R))+'\n')
 selected.append('.gitignore');assert not git('diff','--cached','--name-only');subprocess.run(['git','add','-f','--',*selected],cwd=R,check=True);subprocess.run(['git','-c','user.name=Codex proof engineer','-c','user.email=codex@local.invalid','commit','-q','-m','integrate: accept original-ball compact finite configuration movement'],cwd=R,check=True)
 acc=git('rev-parse','HEAD');e.state['external_reservations']['CX-BOUNDED-FINITE-POINT-MOVE'].update({'state':'MERGED','status':'MERGED','proof_accepted':True,'integration_sha':acc,'receipt':str((M/'L1_ACCEPTED.json').relative_to(R)),'reason':'Actual finite movement producer accepted after independent semantic/fresh kernel and actual integration; wholeglobalfamily/S2open.'});e.event('scoped_finite_move_accepted',integration_sha=acc);e.save();assert not git('status','--porcelain');print(json.dumps({'accepted_sha':acc,'head':git('rev-parse','HEAD'),'controls':len(controls)}),flush=True)
