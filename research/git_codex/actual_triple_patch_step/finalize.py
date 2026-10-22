#!/usr/bin/env python3
import pathlib,json,hashlib,re,datetime,subprocess
R=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=datetime.datetime.now(datetime.timezone.utc).isoformat();cfg=json.loads((R/'environment/environment.json').read_text())
def check(root,m,own=False):
 src=root/'source'/(m+'.lean')
 for p in reversed(sorted((root/'build').glob(m+'-*.json'))):
  a=json.loads(p.read_text())
  if a['exit_code']==0 and a['source_sha256']==a['source_sha256_after']==sha(src) and a.get('olean_sha256')==sha(pathlib.Path(a['olean_path'])):break
 else:raise AssertionError('No source-bound success '+str(src))
 assert a['watchdog_reason'] is None
 assert sha(pathlib.Path(a['source_snapshot']))==a['source_snapshot_sha256']==sha(src)
 assert sha(pathlib.Path(a['log_path']))==a['log_sha256']
 assert sha(pathlib.Path(a['environment_snapshot']))==a['environment_sha256']
 if own:
  assert sha(pathlib.Path(a['environment']))==a['environment_sha256']==a['environment_sha256_after']
  assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',src.read_text())
  assert not re.search(r'^\s*axiom\s',src.read_text(),re.M)
 return {'module':m,'source':str(src),'source_sha256':sha(src),'receipt':str(p),'receipt_sha256':sha(p),'object':a['olean_path'],'object_sha256':a['olean_sha256'],'warnings':pathlib.Path(a['log_path']).read_text().count('warning:')}
mods=['TriplePatchStepTarget','CompactOldTriplePreservation','FixedTriplePatchStep','TriplePatchStepConsumer','AuditTriplePatchStep']
checks=[check(R,m,True) for m in mods]
f=json.loads((R/'TARGET_FREEZE.json').read_text());assert sha(R/f['source'])==f['sha256']
D=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex')
specs=[('actual_local_triple_exclusion','ActualTriplePatchFamily'),('actual_local_triple_exclusion','TripleDifferenceSard'),('actual_local_triple_exclusion','LocalTripleFinal'),('finite_native_patch_family','CompactParameterTube')]
pins=[]
for scope,m in specs:
 a=check(D/scope,m)
 origin=next(pathlib.Path(p)/(m+'.olean') for p in cfg['LEAN_PATH'].split(':') if (pathlib.Path(p)/(m+'.olean')).is_file())
 assert sha(origin)==a['object_sha256'];a['actual_import_origin']=str(origin.resolve());pins.append(a)
(R/'SUPPLIER_PINS.json').write_text(json.dumps({'at':now,'status':'MATCHING_EXISTING_SOURCE_OBJECT_RECEIPTS','bounded_entries_only_no_library_census':True,'suppliers':pins},indent=2)+'\n')
log=(R/'build/AuditTriplePatchStep-001.log').read_text();assert 'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1));assert count==9
record={'task':'ACTUAL-TRIPLE-PATCH-STEP','at':now,'status':'AUTHOR_VERIFIED_COMPLETE_BOUNDED_STEP','official_lean':subprocess.check_output([cfg['lean'],'--version'],text=True).strip(),'frozen_raw_target_unchanged_and_proved':True,'exact_expanded_consumer_compiled':True,'all_owned_std3_safety':'PASS','owned_declarations':count,'owned_logical_modules':4,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'warnings':sum(a['warnings'] for a in checks),'human_expert_semantics':'NOT_REVIEWED','formal_original_freedman_complete':False,'global_triple_exclusion_not_claimed_here':True,'no_foreign_edits':True,'no_git_operations':True,'no_new_models':True,'no_dependency_rebuild':True,'receipts':checks,'remaining':['Global finite triple cover/permutation/master-family assembly is owned by global author','Uniform rank and pair-transversality preservation is provided by global master gate, not this step','Whitney orientation/framing/embedded disks, Whitney moves, DET and final Freedman proof']}
(R/'FINAL_VERIFICATION.json').write_text(json.dumps(record,indent=2)+'\n')
(R/'HANDOFF.json').write_text(json.dumps({'task':record['task'],'at':now,'status':'SUBMITTED_AUTHOR_VERIFIED','scope':str(R),'commit_sha':None,'note':'Root owns host commit; writer performed no Git operations','entry_module':'TriplePatchStepConsumer','namespace':'Poincare4D.ActualTriplePatchStep','exports':['fixedTriplePatchStepTarget_holds','exact_expanded_fixed_triple_step_consumer','exists_old_no_triples_parameter_neighborhood','NoTriplesOn'],'actual_consumer':'bottom_support_hit actual_finite_triple_exclusion fixed original bump pair induction','target':'source/TriplePatchStepTarget.lean','verification':'FINAL_VERIFICATION.json','report':'REPORT.md','attribution':'New Codex fixed-data gate and compact-old-triples preservation consumer; existing actual sum family /6-to8 Sard/relative homotopy reused with original attribution','remaining':record['remaining']},indent=2)+'\n')
paths=[]
for d in ['source','build','environment','provenance']:paths.extend(p for p in (R/d).rglob('*') if p.is_file() and not p.is_symlink())
paths.extend(p for p in R.iterdir() if p.is_file() and p.name!='READY_FOR_COMMIT.json')
files=[{'path':str(p.relative_to(R)),'sha256':sha(p),'bytes':p.stat().st_size} for p in sorted(set(paths))]
(R/'READY_FOR_COMMIT.json').write_text(json.dumps({'task':record['task'],'at':now,'status':'READY_FOR_GUARDED_HOST_COMMIT','scope':str(R),'file_count':len(files),'files':files,'objects_excluded_but_receipted':True,'all_failed_attempts_preserved':True},indent=2)+'\n')
print(json.dumps({'status':record['status'],'all_owned':count,'modules':4,'warnings':record['warnings'],'files':len(files)},indent=2))
