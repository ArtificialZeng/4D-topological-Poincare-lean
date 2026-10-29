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
final_names=['CrossParentPositiveTarget-001','CrossParentJacobianTools-006','CrossParentBaseAngleCore-004','CrossParentRadialCore-004','CrossParentPositiveMain-002','AuditCrossParentPositive-001']
final=[verify(scope/'build'/(n+'.json'),True) for n in final_names]
raw_path='research/git_codex/actual_cross_parent_positive_determinant/source/CrossParentPositiveTarget.lean'
raw_commit=subprocess.check_output(['git','rev-parse',a['raw_freeze']],cwd=repo,text=True).strip()
raw=subprocess.check_output(['git','show',raw_commit+':'+raw_path],cwd=repo)
assert raw==(repo/raw_path).read_bytes()
suppliers=[verify(Path(x)) for x in a['actual_model_supplier_receipts']]
library=J(scope/'environment/dependency_source_bindings.json')
for x in library:
 assert H(x['source'])==x['source_sha256']
 assert H(x['first_provider'])==x['object_sha256']==H(x['canonical_compiled_object'])
 assert resolve(x['module_path'])==Path(x['first_provider'])
log=(scope/'build/AuditCrossParentPositive-001.log').read_text();m=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert m
assert len(re.findall(r'^SUPPLIED ',log,re.M))==1
assert 'STD3 #[propext, Classical.choice, Quot.sound]' in log
version=subprocess.check_output([c['lean'],'--version'],text=True).strip();assert 'version 4.35.0,' in version
result={'task':'CX-CROSS-PARENT-POSITIVE-DETERMINANT','status':'AUTHOR_VERIFIED_EXACT_ACTUAL_CROSS_PARENT_REAL_FOUR_DETERMINANT_POSITIVE','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'lean_version':version,'raw_freeze_commit':raw_commit,'raw_source_sha256':hashlib.sha256(raw).hexdigest(),'raw_unchanged':True,'literal_raw_type':'Poincare4D.ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget','producer':'Poincare4D.ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget_holds','owned_declarations':int(m[1]),'private_declarations':int(m[2]),'generated_declarations':int(m[3]),'actual_proof_closure':int(m[4]),'allowed_axioms':['propext','Classical.choice','Quot.sound'],'literal_raw_types':1,'required_actual_suppliers':len(re.findall(r'^USES ',log,re.M)),'final_builds':final,'source_bound_existing_suppliers':suppliers,'canonical_library_bindings':library,'parent_environment_snapshot_sha256':a['parent_sha256'],'parent_environment_current_matches_capture':H(a['parent'])==a['parent_sha256'],'parent_provider_order_and_aliases_preserved':True,'actual_source_function_unchanged':'ThreeStageSmoothAtlas.crossParent','hypotheses':['q.1.im < 0','-q.1.im < GlobalSelfPlumbing.normalRadius'],'source_stage_determinant':'-2*(rightParameter-leftParameter)','actual_base_stage_determinant':'-1/2 for both Bool values','actual_angle_stage_determinant':'1 for both Bool values','actual_radial_polar_stage_determinant':'(1-d/(2*sqrt(sigma^2+d^2)))*collarRadius1(d,sigma)*collarRadius2(d,sigma)','actual_full_factorization_proved':True,'invertibility_to_sign_shortcut_used':False,'extra_arc_twist_orientation_or_coherence_premises':False,'failed_attempts_preserved':True,'independent_semantic_review':'pending','physical_overlap_inverse_coherence_proved':False,'full_original_orientation_proved':False,'original_theorem_complete':False,'root_next':'Physical cross-parent inverse consumer and native tangent orientation, owned by other authors.'}
assert result['required_actual_suppliers']==41
assert result['owned_declarations']==43 and result['private_declarations']==0 and result['generated_declarations']==11
(scope/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print('VERIFIED',result['owned_declarations'],'owned',result['generated_declarations'],'generated',result['actual_proof_closure'],'closure',result['required_actual_suppliers'],'suppliers',len(final),'clean receipts; exact frozen raw;',len(suppliers),'source-bound actual modules and',len(library),'canonical library bindings')
