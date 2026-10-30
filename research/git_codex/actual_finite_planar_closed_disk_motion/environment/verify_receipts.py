#!/usr/bin/env python3
"""Actual source/receipt/provider binding of finite closed planar disk motion; completed gate checkpoint by root."""
from pathlib import Path
import json,hashlib,re,subprocess
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
e=json.loads((root/'environment/environment.json').read_text())
parent=root.parent/'actual_original_finite_source_foot_normalization';pe=json.loads((root/'environment/parent_environment.json').read_text())
assert e['LEAN_PATH']==str(root/'objects')+':'+pe['LEAN_PATH'] and e['explicit_module_aliases']==pe['explicit_module_aliases'] and e['watchdog']==pe['watchdog']
final=[]
def check(scope,module,receipt,effective,commit=None):
 d=json.loads(receipt.read_text());assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out'),receipt
 for k,p in [('source_sha256',scope/'source'/(module+'.lean')),('source_sha256_after',scope/'source'/(module+'.lean')),('source_snapshot_sha256',Path(d['source_snapshot'])),('log_sha256',Path(d['log_path'])),('olean_sha256',Path(d['olean_path'])),('environment_sha256',Path(d['environment_snapshot'])),('wrapper_sha256',scope/'environment/build.py')]:assert h(p)==d[k],(module,k)
 assert h(scope/'environment/environment.json')==d['environment_sha256']==d['environment_sha256_after']
 assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text()),module
 assert h(effective)==d['olean_sha256']
 assert effective==next(Path(p)/(module+'.olean') for p in e['LEAN_PATH'].split(':') if (Path(p)/(module+'.olean')).exists()),(module,'shadowed provider')
 if commit:assert subprocess.check_output(['git','show',commit+':research/git_codex/'+scope.name+'/source/'+module+'.lean'],cwd=root)==(scope/'source'/(module+'.lean')).read_bytes()
 final.append(dict(scope=scope.name,module=module,receipt=str(receipt),source_sha256=d['source_sha256'],log_sha256=d['log_sha256'],object_sha256=d['olean_sha256'],effective_object=str(effective),fixed_proof=commit,warnings=0))
for f in sorted((root/'source').glob('*.lean')):
 module=f.stem
 check(root,module,sorted((root/'build').glob(module+'-*.json'))[-1],root/'objects'/(module+'.olean'))
assert len(final)==29
provider=json.loads((root/'EXPLICIT_PROVIDERS.json').read_text())
base=root.parents[2]
for x in provider['new']:
 src=base/x['source'];local=base/x['local_source']
 assert h(src)==x['source_sha256'] and h(local)==x['local_source_sha256']
 expected=re.sub(r'(?m)^(import\s+)([^\s]+)',lambda m:m[1]+provider['module_renames'].get(m[2],m[2]),src.read_text())
 assert expected==local.read_text(),x['module']
 assert x['linked']==False
for x in provider['frontier']:
 obj=Path(x['object']);assert h(obj)==x['object_sha256']
 assert obj==next(Path(z)/(x['module'].replace('.','/')+'.olean') for z in e['LEAN_PATH'].split(':') if (Path(z)/(x['module'].replace('.','/')+'.olean')).exists())
assert provider['frontier_differences']==[]
assert not (root/'objects/DifferentialGeometry').exists()
assert h(root/'source/FinitePlanarClosedDiskMain.lean')=='bc3e884c04458993cbac5f059ee536a91557f2640a5712ac0299309090d937a1'
assert h(root/'objects/FinitePlanarClosedDiskMain.olean')=='393150e3677ba36e42c19785a2fe26a881709bc405d779ff08ef7ca5225a4341'
raw=parent/'source/ActualFiniteSourceFootTarget.lean'
assert subprocess.check_output(['git','show','e4b1c177ee83b33fbf5d0739351b67ee4f4623c6:research/git_codex/'+parent.name+'/source/ActualFiniteSourceFootTarget.lean'],cwd=root)==raw.read_bytes()
packets=[]
for module in ['PlanarReferenceAuditA','PlanarReferenceAuditB','PlanarMotionAudit','FinitePlanarClosedDiskAudit']:
 receipt=json.loads(sorted((root/'build').glob(module+'-*.json'))[-1].read_text());log=Path(receipt['log_path']).read_text()
 g=re.search(r'ALL (\d+) private (\d+) generated (\d+)(?: CLOSURE (\d+))? STD3',log);assert g
 packets.append(dict(module=module,all_owned=int(g[1]),private=int(g[2]),generated=int(g[3]),closure=int(g[4]) if g[4] else None,actual_suppliers=re.findall(r'^USES (.+)$',log,re.M)))
last=packets[-1]
assert len(last['actual_suppliers'])==24
assert 'SUPPLIED Poincare4D.ActualFinitePlanarClosedDiskMotion.finitePlanarClosedDiskTarget_holds Poincare4D.ActualOriginalFiniteSourceFootNormalization.finitePlanarClosedDiskTarget' in log
v=dict(status='AUTHOR_COMPILED_FULL_FINITE_PLANAR_CLOSED_DISK_MOTION',final_zero_warning_module_count=len(final),final_modules=final,owned_packet_total=sum(x['all_owned'] for x in packets),private_packet_total=sum(x['private'] for x in packets),generated_packet_total=sum(x['generated'] for x in packets),packets=packets,final_actual_closure=last['closure'],final_actual_supplier_count=24,exact_raw_producer_count=1,raw_freeze='e4b1c177ee83b33fbf5d0739351b67ee4f4623c6',named_reference_alias_count=17,unchanged_frontier_object_count=len(provider['frontier']),only_import_names_rewritten=True,existing_providers_replaced=False,partial_namespace_tree_removed=True,full_closed_labelled_disk_formula_proved=True,whole_conjugating_exterior_proved=True,empty_labels_included=True,successful_corridor_or_motion_input=False,proof_author='foot_isotopy_annular_control',root_relay='Model capacity error after actual Main003 and three audit packets; no live writer; root repaired final gate namespace Metric.thickening_closedBall to actual global thickening_closedBall. No mathematics changed.',original_G_assembly_supplied_in_this_scope=False,whole_standard_block_or_Whitney_DET_or_Casson_or_cancellation_claimed=False,original_poincare_complete=False,independent_semantic_review='PENDING scoped actual finite motion / original whole-cut milestone',finite_guards_unchanged=True,failed_attempts_preserved=True)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n');print('29 finalZERO modules; ALL'+str(v['owned_packet_total'])+'/private'+str(v['private_packet_total'])+'/generated'+str(v['generated_packet_total'])+'/std3; closure'+str(last['closure'])+';24actualsuppliers/1frozenraw; ORIGINAL THEOREM UNPROVED')
