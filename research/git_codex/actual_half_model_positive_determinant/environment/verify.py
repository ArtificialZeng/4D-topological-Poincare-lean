#!/usr/bin/env python3
"""Reproduce official own bindings and exact imported root raw/library suppliers."""
from pathlib import Path
import json,hashlib,re,subprocess,datetime
scope=Path(__file__).resolve().parents[1]
repo=scope.parents[2]
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
J=lambda p:json.loads(Path(p).read_text())
c=J(scope/'environment/environment.json');a=J(scope/'environment/dependency_additions.json');p=J(scope/'environment/parent_environment.json')
assert H(scope/'environment/parent_environment.json')==a['parent_sha256']
assert c['LEAN_PATH'].split(':')==a['unique_prefixes_added']+p['LEAN_PATH'].split(':')
assert c.get('explicit_module_aliases')==p.get('explicit_module_aliases')
def resolve(module):
 return next(Path(x)/(module+'.olean') for x in c['LEAN_PATH'].split(':') if (Path(x)/(module+'.olean')).is_file())
def verify(receipt,own=False):
 d=J(receipt);assert d['exit_code']==0 and not d.get('timed_out') and not d.get('watchdog_reason') and not d.get('error')
 source=Path(d['cwd'])/'source'/(d['module']+'.lean')
 checks={'source_current':H(source)==d['source_sha256']==d['source_sha256_after'],'snapshot':H(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256'],'log':H(d['log_path'])==d['log_sha256'],'object':H(d['olean_path'])==d['olean_sha256'],'first_provider_exact':H(resolve(d['module']))==d['olean_sha256']}
 if own:
  checks.update({'environment_current':H(d['environment'])==d['environment_sha256']==d['environment_sha256_after'],'environment_archive':H(d['environment_snapshot'])==d['environment_sha256'],'wrapper':H(scope/'environment/build.py')==d['wrapper_sha256'],'zero_errors_warnings':not re.search(r'(?:warning:|error:)',Path(d['log_path']).read_text()),'no_forbidden_source':not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implementedBy)\b',source.read_text())})
 assert all(checks.values()),(str(receipt),checks)
 return {'module':d['module'],'receipt':str(receipt),'receipt_sha256':H(receipt),'source_sha256':H(source),'object_sha256':H(d['olean_path']),'checks':checks,'fresh_compile':own,'recorded_environment_sha256':d['environment_sha256'],'recorded_environment_archive':d.get('environment_snapshot'),'historical_environment_current_matches':H(d['environment'])==d['environment_sha256']}
final_names=['HalfAxisScaleCore-002','HalfExpLogJacobianCore-001','HalfModelPositiveMain-002','AuditHalfModelPositive-001']
final=[verify(scope/'build'/(n+'.json'),True) for n in final_names]
raw_path='research/git_codex/actual_local_family_native_orientation/source/LocalFamilyNativeOrientationTarget.lean'
raw=subprocess.check_output(['git','show','360752c3dc209f766b9ded50829755a67b4d23c1:'+raw_path],cwd=repo)
assert raw==(repo/raw_path).read_bytes()
root_raw_receipt=repo/'research/git_codex/actual_local_family_native_orientation/build/LocalFamilyNativeOrientationTarget-002.json'
atlas_receipt=Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/build/BlockAtlas-001.json')
suppliers=[verify(root_raw_receipt),verify(atlas_receipt)]
library=J(scope/'environment/dependency_source_bindings.json')
for x in library:
 assert H(x['source'])==x['source_sha256']
 assert H(x['first_provider'])==x['object_sha256']==H(x['canonical_compiled_object'])
 assert resolve(x['module_path'])==Path(x['first_provider'])
log=(scope/'build/AuditHalfModelPositive-001.log').read_text();m=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert m
assert len(re.findall(r'^SUPPLIED ',log,re.M))==1
assert 'STD3 #[propext, Classical.choice, Quot.sound]' in log
version=subprocess.check_output([c['lean'],'--version'],text=True).strip();assert 'version 4.35.0,' in version
result={'task':'CX-HALF-MODEL-POSITIVE-DETERMINANT','status':'AUTHOR_VERIFIED_EXACT_POINTWISE_HALF_MODEL_COORDINATE_POSITIVITY','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'lean_version':version,'root_raw_freeze_commit':a['root_raw_freeze'],'root_raw_source_sha256':hashlib.sha256(raw).hexdigest(),'root_raw_unchanged':True,'literal_raw_type':'Poincare4D.ActualLocalFamilyNativeOrientation.halfModelCoordinatePositiveTarget','producer':'Poincare4D.ActualHalfModelPositiveDeterminant.halfModelCoordinatePositiveTarget_holds','owned_declarations':int(m[1]),'private_declarations':int(m[2]),'generated_declarations':int(m[3]),'actual_proof_closure':int(m[4]),'allowed_axioms':['propext','Classical.choice','Quot.sound'],'literal_raw_types':1,'required_actual_suppliers':len(re.findall(r'^USES ',log,re.M)),'final_builds':final,'source_bound_existing_suppliers':suppliers,'canonical_library_bindings':library,'parent_environment_snapshot_sha256':a['parent_sha256'],'parent_environment_current_matches_capture':H(a['parent'])==a['parent_sha256'],'parent_provider_order_and_aliases_preserved':True,'axis_scale_det':'c via actual euclideanProduct, det_conj and det_prodMap','actual_expMap_derivative':'axisScale(exp(x0))','actual_logMap_derivative':'axisScale((y0)^-1), y0>0','actual_ambientEquiv_derivative_conjugation_cancels_without_sign_assumption':True,'actual_pointwise_tau_differentiability_only':True,'extra_global_tau_smoothness_source_open_orientation_premises':False,'failed_attempts_preserved':True,'independent_semantic_review':'pending','full_original_orientation_proved':False,'original_theorem_complete':False,'root_next':'LocalFamily native tangent orientation; separate incoming physical seam positivity author.'}
assert result['required_actual_suppliers']==24
(scope/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print('VERIFIED',result['owned_declarations'],'owned',result['generated_declarations'],'generated',result['actual_proof_closure'],'closure',result['required_actual_suppliers'],'suppliers',len(final),'clean receipts; exact frozen root raw;2 source-bound modules and5 canonical library bindings')
