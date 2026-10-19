import json, hashlib, subprocess, sys, datetime
from pathlib import Path
ROOT=Path('/Users/zeng/Lean4D-worktrees/integration'); C=Path('/Users/zeng/Lean4D-worktrees/codex')
sys.path.insert(0,str(ROOT/'tools'))
from proof_orchestrator.core import Engine
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT,text=True).strip()
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def commit(paths,msg):
 assert not git('diff','--cached','--name-only')
 subprocess.run(['git','add','-f','--',*paths],cwd=ROOT,check=True)
 subprocess.run(['git','-c','user.name=Codex proof engineer','-c','user.email=codex@local.invalid','commit','-q','-m',msg],cwd=ROOT,check=True)
e=Engine(ROOT/'coord/orchestrator/config.json')
with e.lock():
 assert not git('status','--porcelain'), 'integration must be clean'
 assert not e.state.get('jobs'), 'native jobs active'
 for rev in ['33457e0979ad7538134cd650953e235fa6c93ae8','edbda12e4163fcdbc3d10c2cacc8337b829a9264','ed4bcbea2770776c91d6031ef56af215caab2ed9']:
  subprocess.run(['git','-c','user.name=Codex proof engineer','-c','user.email=codex@local.invalid','cherry-pick',rev],cwd=ROOT,check=True,stdout=subprocess.DEVNULL)
 print('intake_commits',git('rev-parse','HEAD'),flush=True)
 R=C/'research/git_codex/centered_fresh_reference_gate'; B=R/'fresh_gate_02'; F=R/'FINAL_FREEZE.json'
 assert sha(F)=='f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b'
 controls=json.loads((B/'hashes-after.json').read_text())
 for x in json.loads(F.read_text())['files']: controls[str(R/x['path'])]=x['sha256']
 controls[str(F)]=sha(F)
 for rec in json.loads((B/'fresh-source-object-pairs.json').read_text()).values():
  controls.update(rec['family']);controls[rec['source']]=rec['source_sha256'];controls[rec['original_source']]=rec['source_sha256']
 for p,h in controls.items(): assert sha(p)==h,p
 aliases=json.loads((B/'namespace-aliases.json').read_text())
 for a,p in aliases.items(): assert str(Path(a).resolve())==p,a
 task='CX-ORIGINAL-CENTER-INTEGRATION'; M=ROOT/'coord/milestones'/task;M.mkdir(exist_ok=False)
 write(M/'PRIOR_HASH_CONTROLS.json',controls)
 write(M/'environment.json',{'LEAN_PATH':str(B/'objects'),'scope':'Exact independent fresh12 bank with 277 genuinely source-produced reference families under recorded exact compiler-companion disposition 06bb278b. Terminal source compiled fresh in integration. Original strict reference FAIL remains preserved.'})
 source='research/git_codex/puncture_centered_tube/PunctureCenteredTube.lean'; sourceSHA=sha(ROOT/source)
 assert sourceSHA=='dacc4bfddfbd46efcbf603cde6be3af01b4aae21ff429210e6c51b0bfe15231c'
 pr=subprocess.run(['python3','tools/lean_check.py','--task',task,'--environment',str((M/'environment.json').relative_to(ROOT)),source],cwd=ROOT,text=True,capture_output=True)
 (M/'driver.log').write_text(pr.stdout+pr.stderr);print(pr.stdout,flush=True);assert pr.returncode==0
 vpath=next(M.glob('*/verification.json')); V=vpath.parent;v=json.loads(vpath.read_text());assert v['all_owned_count']==5 and v['axiom_audit_exit']==0
 actual=dict(json.loads((V/'actual-loader.json').read_text()));expected=json.loads((B/'actual-loader.json').read_text());assert set(actual)==set(expected) and len(actual)==6376
 for name,p in actual.items():
  if name=='PunctureCenteredTube':assert Path(p).resolve()==Path(v['objects'])/'PunctureCenteredTube.olean'
  else:assert Path(p).resolve()==Path(expected[name]).resolve(),name
 for p,h in controls.items():assert sha(p)==h,p
 for a,p in aliases.items():assert str(Path(a).resolve())==p,a
 assert sha(ROOT/source)==sourceSHA and not v['runs'][0]['diagnostics']
 post={'pass':True,'peer_final_sha256':sha(F),'source_sha256':sourceSHA,'fresh_target_owned':5,'fresh_downstream_peer_modules':12,'peer_strict_owned':71,'actual_loader':6376,'exact_inherited_paths':True,'prior_controls_unchanged':len(controls),'reference277_strict_fail_preserved':True,'exact_reference_disposition':'06bb278bd2cff40305d0102037e7661876865b5c','kernel_receipt_sha256':sha(vpath),'utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
 write(V/'INTEGRATION_POSTCHECK.json',post)
 receipt={'task':'CX-PUNCTURE-CENTERED-TUBE','level':'L1','status':'SCOPED_INDEPENDENT_REVIEW_AND_ACTUAL_INTEGRATION_ACCEPTED','author':'Codex; dependencies include DeepSeek DS005/006/007 and unchanged reference mathematics','proof_commit':'33457e0979ad7538134cd650953e235fa6c93ae8','semantic_peer_commit':'edbda12e4163fcdbc3d10c2cacc8337b829a9264','fresh_affected_closure_peer_commit':'ed4bcbea2770776c91d6031ef56af215caab2ed9','peer_final_sha256':sha(F),'source_sha256':sourceSHA,'exact_result':'For literal metrizable contractible puncture and arbitrary original q, construct a regular ray chart centered at q and an identity-start continuous open-embedding family whose final whole range omits an actual open neighborhood containing q. No seed/chart/engulfer as input. Singleton scope only.','integration_kernel_receipt':str(vpath.relative_to(ROOT)),'integration_kernel_receipt_sha256':sha(vpath),'postcheck_sha256':sha(V/'INTEGRATION_POSTCHECK.json'),'strict_target_std3':True,'fresh_target_owned':5,'reference_production_disposition':post['exact_reference_disposition'],'reference277_original_strict_fail_preserved':True,'prior_controls_unchanged':len(controls),'unpaired_current_only':0,'human_expert_semantic_confirmation':False,'native_opposite_engineer_scheduler_seal':False,'full_original_theorem_proved':False,'date_utc':post['utc']}
 write(M/'L1_ACCEPTED.json',receipt)
 selected=[];omitted=[]
 for p in sorted(M.rglob('*')):
  if not p.is_file():continue
  if p.stat().st_size<=262144:selected.append(str(p.relative_to(ROOT)))
  else:omitted.append({'absolute_path':str(p),'bytes':p.stat().st_size,'sha256':sha(p)})
 write(M/'LOCAL_EVIDENCE_INDEX.json',{'retained_locally':omitted});selected.append(str((M/'LOCAL_EVIDENCE_INDEX.json').relative_to(ROOT)))
 with (ROOT/'.gitignore').open('a') as f:
  for x in omitted:f.write('\n/'+str(Path(x['absolute_path']).relative_to(ROOT))+'\n')
 selected.append('.gitignore');commit(selected,'integrate: accept original-point puncture tube after fresh affected-closure review')
 accepted=git('rev-parse','HEAD')
 lease=e.state['external_reservations']['CX-PUNCTURE-CENTERED-TUBE'];lease.update({'state':'MERGED','status':'MERGED','proof_accepted':True,'integration_sha':accepted,'receipt':str((M/'L1_ACCEPTED.json').relative_to(ROOT)),'receipt_sha256':sha(M/'L1_ACCEPTED.json'),'reason':'Original-q singleton producer independently reviewed and fresh affected closure accepted; exact reference compiler-companion disposition preserved; global family/S2 still open.'})
 e.event('manual_scoped_l1_acceptance',task='CX-PUNCTURE-CENTERED-TUBE',integration_sha=accepted);e.save()
 assert not git('status','--porcelain')
 print(json.dumps({'accepted_sha':accepted,'head':git('rev-parse','HEAD'),'controls':len(controls),'all_owned':5}),flush=True)
