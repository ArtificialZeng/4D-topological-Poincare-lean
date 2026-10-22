#!/usr/bin/env python3
"""Source-bound complete analytic milestone; no recompilation or Git mutation."""
import pathlib,json,hashlib,re,datetime,subprocess
R=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
config=json.loads((R/'environment/environment.json').read_text())
owned=['FiniteSelfTransversalityTarget','OriginalPairPacket','OriginalMasterBall','ResidualTransversality','FiniteTransverseChoice','MasterRelativeReplacement','FiniteSelfTransversalityFinal','FiniteSelfTransversalityConsumer','ContinuousSelfTransversalityTarget','ContinuousSelfTransversality','ContinuousSelfTransversalityConsumer','AuditFiniteSelfTransversality','AuditFiniteSelfTransversalityComplete']
def latest_matching(root,m):
 src=root/'source'/(m+'.lean')
 for p in reversed(sorted((root/'build').glob(m+'-*.json'))):
  a=json.loads(p.read_text())
  if a['exit_code']==0 and a['source_sha256']==a['source_sha256_after']==sha(src) and a.get('olean_sha256')==sha(pathlib.Path(a['olean_path'])):return p,a,src
 raise AssertionError('No actual matching successful receipt for '+str(src))
def verify(root,m,own=False):
 p,a,src=latest_matching(root,m)
 assert a['watchdog_reason'] is None
 assert sha(pathlib.Path(a['source_snapshot']))==a['source_snapshot_sha256']==sha(src)
 assert sha(pathlib.Path(a['log_path']))==a['log_sha256']
 assert sha(pathlib.Path(a['environment_snapshot']))==a['environment_sha256']
 if own:
  assert sha(pathlib.Path(a['environment']))==a['environment_sha256']==a['environment_sha256_after']
  assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',src.read_text())
  assert not re.search(r'^\s*axiom\s',src.read_text(),re.M)
 return {'module':m,'source':str(src),'source_sha256':sha(src),'receipt':str(p),'receipt_sha256':sha(p),'olean':a['olean_path'],'olean_sha256':a['olean_sha256'],'warnings':pathlib.Path(a['log_path']).read_text().count('warning:')}
checks=[verify(R,m,True) for m in owned]
for freeze in ['TARGET_FREEZE.json','CONTINUOUS_TARGET_FREEZE.json']:
 f=json.loads((R/freeze).read_text());assert sha(R/f['source'])==f['sha256']
D=pathlib.Path('/Users/zeng/Lean4D-worktrees')
supplier_specs=[('codex-2','actual_immersion_self_pairs','ActualSelfPairsFinal'),('codex-2','actual_relative_pair_cover','RelativePairCover'),('codex-desk','finite_native_patch_family','FinitePatchFamilyFinal'),('codex-desk','finite_native_patch_family','FinitePatchPrefixEquations'),('codex-desk','finite_native_patch_family','FiniteMasterNearDiagonal'),('codex-desk','parametric_immersion_separation','ParametricUniformSeparation'),('codex-desk','parametric_native_rank_stability','ParametricRankStability'),('codex-desk','parametric_native_rank_stability','ParametricRankConsumers'),('codex-2','actual_rank_transverse_step','RankTransverseStep'),('codex-2','actual_local_pair_transversality','LocalPairPerturbation')]
suppliers=[]
for wt,scope,m in supplier_specs:
 a=verify(D/wt/'research/git_codex'/scope,m)
 selected=next(pathlib.Path(p)/(m+'.olean') for p in config['LEAN_PATH'].split(':') if (pathlib.Path(p)/(m+'.olean')).is_file())
 assert sha(selected)==a['olean_sha256']
 a['actual_selected_object_origin']=str(selected.resolve());suppliers.append(a)
(R/'SUPPLIER_PINS.json').write_text(json.dumps({'at':now,'purpose':'Bounded actual mathematical entry-supplier pins; no library census or recompilation','status':'MATCHING_SOURCE_OBJECT_RECEIPTS','suppliers':suppliers},indent=2)+'\n')
audit=(R/'build/AuditFiniteSelfTransversalityComplete-001.log').read_text()
assert 'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in audit
count=int(re.search(r'^COUNT\t(\d+)$',audit,re.M).group(1));assert count==38
version=subprocess.check_output([config['lean'],'--version'],text=True).strip()
record={'task':'ACTUAL-FINITE-SELF-TRANSVERSALITY','at':now,'status':'AUTHOR_VERIFIED_COMPLETE_ANALYTIC_MODULE','official_lean':version,'smooth_frozen_raw_target_unchanged_and_proved':True,'continuous_frozen_raw_target_unchanged_and_proved':True,'both_exact_expanded_consumers_compiled':True,'all_owned_std3_safety':'PASS','owned_logical_declarations':count,'owned_logical_modules':11,'executed_gate':'AuditFiniteSelfTransversalityComplete-001','earlier_smooth_gate':'SMOOTH_CHECKPOINT.json','allowed_axioms':['propext','Classical.choice','Quot.sound'],'warnings':sum(x['warnings'] for x in checks),'human_expert_semantics':'NOT_REVIEWED','independent_scoped_review':'ARRANGED_BY_PARENT_SEPARATE_FROM_AUTHOR_GATE','formal_original_freedman_complete':False,'no_git_operations':True,'no_foreign_edits':True,'no_new_model_calls':True,'no_dependency_rebuild':True,'supplier_pins':'SUPPLIER_PINS.json','receipts':checks,'honest_remaining':['Triple-point avoidance is NOT implied or proved','Global orientation/whisker/group-ring comparison','Whitney framing and embedded Whitney disks','Whitney moves and geometric handle cancellation','Casson/DET/Freedman final theorem and its remaining prerequisites']}
(R/'FINAL_VERIFICATION.json').write_text(json.dumps(record,indent=2)+'\n')
(R/'HANDOFF.json').write_text(json.dumps({'task':record['task'],'at':now,'status':'SUBMITTED_AUTHOR_VERIFIED','scope':str(R),'commit_sha':None,'note':'Root owns guarded host commit; this writer performed no Git operations','entry_module':'ContinuousSelfTransversalityConsumer','namespace':'Poincare4D.ActualFiniteSelfTransversality','exports':['finiteSelfTransversalityTarget_holds','exact_original_expanded_consumer','continuousSelfTransversalityTarget_holds','exact_original_continuous_expanded_consumer'],'raw_smooth_target':'source/FiniteSelfTransversalityTarget.lean','raw_continuous_target':'source/ContinuousSelfTransversalityTarget.lean','verification':'FINAL_VERIFICATION.json','report':'REPORT.md','attribution':'New Codex scoped finite assembly, master-window/residual/finite-coordinate proof and actual homotopy; existing C2 immersion, carrier pair cover, support master-family, root compact-rank/fixed-bump Sard and DS089 actual derivative suppliers retain original attribution','next_consumer':'Actual relative Whitney immersed filling self-intersection geometry with finite actual pair indexing; triple-point/orientation/framing obligations remain explicit','remaining':record['honest_remaining']},indent=2)+'\n')
paths=[]
for d in ['source','build','environment','provenance']:
 paths.extend(p for p in (R/d).rglob('*') if p.is_file() and not p.is_symlink())
paths.extend(p for p in R.iterdir() if p.is_file() and p.name!='READY_FOR_COMMIT.json')
files=[{'path':str(p.relative_to(R)),'sha256':sha(p),'bytes':p.stat().st_size} for p in sorted(set(paths))]
(R/'READY_FOR_COMMIT.json').write_text(json.dumps({'task':record['task'],'at':now,'status':'READY_FOR_GUARDED_HOST_COMMIT','scope':str(R),'file_count':len(files),'files':files,'objects_excluded_but_receipted':True,'all_failed_attempts_preserved':True},indent=2)+'\n')
print(json.dumps({'status':record['status'],'all_owned':count,'logical_modules':11,'warnings':record['warnings'],'files':len(files)},indent=2))
