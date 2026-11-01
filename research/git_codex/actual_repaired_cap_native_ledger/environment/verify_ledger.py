#!/usr/bin/env python3
from pathlib import Path
import datetime,hashlib,json,re,subprocess
root=Path(__file__).resolve().parent.parent;repo=root.parents[2]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
warnings=lambda p:len(re.findall(r'(?m)^.*:\d+:\d+: warning:',Path(p).read_text()))
cfg=root/'environment/environment.json';env=json.loads(cfg.read_text())
def first_object(m):
 return next((Path(p)/(m.replace('.','/')+'.olean') for p in env['LEAN_PATH'].split(':') if (Path(p)/(m.replace('.','/')+'.olean')).exists()),None)
def bound_receipt(src,obj,own=False):
 matches=[]
 for p in (obj.parent.parent/'build').glob(src.stem+'-*.json'):
  j=json.loads(p.read_text())
  if j.get('exit_code')==0 and j.get('source_sha256')==sha(src)==j.get('source_sha256_after') and j.get('olean_sha256')==sha(obj):matches.append((p,j))
 assert matches,('No current source/object receipt',src,obj)
 p,j=max(matches,key=lambda x:x[0].name)
 assert sha(j['source_snapshot'])==j['source_snapshot_sha256']==sha(src)
 assert sha(j['log_path'])==j['log_sha256']
 assert sha(j['olean_path'])==sha(obj)
 if own:
  assert sha(cfg)==j['environment_sha256']==j['environment_sha256_after']==sha(j['environment_snapshot'])
  assert sha(root/'environment/build.py')==j['wrapper_sha256']
  assert not j['watchdog_reason']
  assert 'warning:' not in Path(j['log_path']).read_text()
 return p,j
mods=['RepairedNativeTarget', 'RepairedSelfNative', 'RepairedSelfSets', 'RepairedMixedNative', 'RepairedMixedSets', 'RepairedNativeCore', 'RepairedNativeMain', 'AuditRepairedNativeLocal', 'AuditRepairedNative'];accepted=[]
parent=json.loads((root/'environment/parent_environment.json').read_text())
provenance=json.loads((root/'environment/PROVENANCE.json').read_text())
assert sha(root/'environment/parent_environment.json')==provenance['parent_sha256']==sha(provenance['parent_environment'])
parent_verification=json.loads((Path(provenance['parent_environment']).parent.parent/'VERIFICATION.json').read_text())
assert parent_verification['environment_sha256']==provenance['parent_sha256']
assert env['LEAN_PATH'].split(':')==[str(root/'objects')]+parent['LEAN_PATH'].split(':')
assert env['watchdog']==parent['watchdog']
assert env['explicit_module_aliases']==parent['explicit_module_aliases']
for m in mods:
 src=root/'source'/(m+'.lean');obj=root/'objects'/(m+'.olean')
 assert first_object(m)==obj,('Own module shadow',m)
 assert not any((Path(p)/(m+'.olean')).exists() for p in parent['LEAN_PATH'].split(':')),('Parent name collision',m)
 p,j=bound_receipt(src,obj,True)
 accepted.append(dict(module=m,source=str(src),source_sha256=sha(src),receipt=str(p),receipt_sha256=sha(p),source_snapshot=j['source_snapshot'],log=j['log_path'],log_sha256=j['log_sha256'],object=str(obj),object_sha256=sha(obj),exit_code=0,warning_count=0,started_at=j['started_at'],finished_at=j['finished_at']))
freeze='c27e10da346974367e936a7f4868dee277d74605';raw=root/'source/RepairedNativeTarget.lean'
golden=subprocess.check_output(['git','show',freeze+':'+str(raw.relative_to(repo))],cwd=repo)
assert golden==raw.read_bytes(),'Frozen raw changed'
log=Path(accepted[-1]['log']).read_text()
summary=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) STD3',log)
assert summary,'Actual owned/closure gate missing'
assert 'EXACT_TWO_REPAIRED_NATIVE_RAW_TWO_LITERAL_SAME_R_F_ALL_M_REAL_TRANSPORT_AND_PHYSICAL_IMAGES' in log
counts=dict(zip(['final_owned','final_private','final_generated','actual_closure','actual_suppliers','exact_targets'],map(int,summary.groups())))
ll=Path(accepted[-2]['log']).read_text()
lm=re.search(r'LOCAL_OWNED (\d+) private (\d+) generated (\d+) MODULES (\d+) STD3',ll)
assert lm,'Missing local gate'
lv=list(map(int,lm.groups()))
coverage=[dict(gate='AuditRepairedNativeLocal',modules=['RepairedNativeTarget', 'RepairedSelfNative', 'RepairedSelfSets', 'RepairedMixedNative', 'RepairedMixedSets', 'AuditRepairedNativeLocal'],all_owned=lv[0],private=lv[1],generated=lv[2]),dict(gate='AuditRepairedNative',modules=['RepairedNativeCore', 'RepairedNativeMain', 'AuditRepairedNative'],all_owned=counts['final_owned'],private=counts['final_private'],generated=counts['final_generated'])]
assert lv[3]==len(coverage[0]['modules'])
flat=[m for packet in coverage for m in packet['modules']]
assert len(flat)==len(set(flat))==len(mods) and set(flat)==set(mods)
counts.update(all_owned=lv[0]+counts['final_owned'],private=lv[1]+counts['final_private'],generated=lv[2]+counts['final_generated'])
providers=['UnitGClearRepairTarget', 'UnitGClearRepairCore', 'UnitGClearRepairMain', 'UnitGClearTarget', 'UnitGClearRoom', 'UnitGClearMixed', 'UnitGClearMain', 'UnitRelativeIntegerTarget', 'UnitRelativeFamilyCore', 'UnitRelativeIntegerMain', 'UnitCapInsertionTarget', 'UnitCapSourceCore', 'UnitCapDomainCore', 'UnitCapPasteCore', 'UnitCapInsertionCore', 'UnitCapInsertionMain', 'UnitPolarTwistTarget', 'UnitPolarCoordinates', 'UnitPolarTwistCore', 'UnitPolarTwistMain', 'IntegerFrequencyPatchTarget', 'FrequencyGeometry', 'FrequencyEmbedding', 'IntegerFrequencyFinal', 'IntegerNegativeStrip', 'UnitBoundaryPolarTarget', 'UnitBoundaryPolarMain', 'DoublePointDerivative', 'UnitSelfPairTarget', 'UnitSelfModel', 'UnitSelfRoom', 'UnitSelfCoordinates', 'UnitSelfTransfer', 'UnitSelfPairCore', 'UnitSelfRepair', 'UnitSelfPairMain', 'ActualSelfPairsTarget', 'TransverseSelfPairGeometry', 'DoublePointTarget', 'IsolatedMixedPlumbingTarget', 'NativeComplementaryDifferenceCore', 'OriginalMixedTransportTarget', 'FiniteTripleExclusionTarget', 'OriginalBoundaryCleanTarget'];pins=[]
for m in providers:
 obj=first_object(m);assert obj,('Missing provider',m)
 src=obj.parent.parent/'source'/(m+'.lean');rp,j=bound_receipt(src,obj)
 worktree=next(p for p in src.parents if (p/'.git').exists())
 rel=str(src.relative_to(worktree))
 commit=subprocess.check_output(['git','log','-1','--format=%H','--',rel],cwd=worktree,text=True).strip()
 assert commit,('No provider source Git history',m)
 golden=subprocess.check_output(['git','show',commit+':'+rel],cwd=worktree)
 assert hashlib.sha256(golden).hexdigest()==sha(src),('Provider Git/source mismatch',m)
 pins.append(dict(module=m,first_object=str(obj),object_sha256=sha(obj),source=str(src),source_sha256=sha(src),receipt=str(rp),receipt_sha256=sha(rp),source_snapshot=j['source_snapshot'],log=j['log_path'],log_sha256=j['log_sha256'],actual_source_git_commit=commit,source_git_bytes_match=True,historical_warning_count=warnings(j['log_path']),dependency_boundary_only=True,fresh_compile_claimed=False))
mathlib=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
library=[]
for m in ['Mathlib.Geometry.Manifold.LocalDiffeomorph','Mathlib.Geometry.Manifold.MFDeriv.Basic']:
 obj=first_object(m);src=mathlib/(m.replace('.','/')+'.lean')
 assert obj and src.exists(),('Missing actual library provider',m)
 library.append(dict(module=m,first_object=str(obj),object_sha256=sha(obj),source=str(src),source_sha256=sha(src),limitation='Inherited official435 library object; source/object independently pinned, no fresh source-build receipt asserted'))
aliased=[]
for name,d in env['explicit_module_aliases'].items():
 alias=first_object(name);assert alias and sha(alias)==d['sha256']==sha(d['original_object'])
 aliased.append(dict(module=name,first_object=str(alias),object_sha256=sha(alias),original_object=d['original_object'],reason=d['reason']))
attempts=[]
for p in sorted((root/'build').glob('*.json')):
 j=json.loads(p.read_text());attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),source_sha256=j['source_sha256'],exit_code=j['exit_code'],watchdog_reason=j['watchdog_reason'],source_changed_during_compile=j['source_sha256']!=j['source_sha256_after'],warning_count=warnings(j['log_path'])))
r=dict(status='PASS_TWO_EXACT_REPAIRED_NATIVE_RAW_OWNED_STD3_SAFETY_COMPLETE_ACTUAL_CLOSURE',task='CX-REPAIRED-CAP-NATIVE-LEDGER-20261101',checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze_commit=freeze,frozen_raw_git_bytes_match=True,accepted=accepted,selected_provider_pins=pins,owned_coverage_packets=coverage,official_library_pins=library,explicit_alias_pins=aliased,**counts,standard_axioms=['propext','Classical.choice','Quot.sound'],all_attempts_retained=attempts,attempt_count=len(attempts),failed_attempts=sum(a['exit_code']!=0 for a in attempts),guard_hits=sum(a['watchdog_reason'] is not None for a in attempts),environment_sha256=sha(cfg),guard_unchanged=env['watchdog'],heartbeat_limit=8000000,parent_environment_preserved_with_only_own_prefix=True,math_sources_fixed=True,independent_semantic_review='NOT_PERFORMED_BY_AUTHOR_GATE',actual_transported_self_native_difference_equalities=True,actual_native_self_difference_surjective=True,actual_product_source_mixed_difference_and_surjectivity=True,literal_selfpairs_and_physical_doubleimages_equal=True,actual_mixed_pairs_and_cap_source_sets_equal=True,both_true_mixed_triple_exclusions=True,whole_boundary_self_clean_preserved=True,canonical_actual_pair_swap_involution=True,physical_mixed_pair_image_injective=True,old_boundary_clean_discharges_unique_anchor=True,same_R_F_all_integer_parameters=True,no_new_ledger_success_input=True,new_full_Ready_canonical_normal2disk_or_annulus_claimed=False,independent_Whitney_prescription_proved=False,full_original_theorem_proved=False)
(root/'VERIFICATION.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({k:r[k] for k in ['status',*counts,'attempt_count','failed_attempts','guard_hits']},indent=2))
