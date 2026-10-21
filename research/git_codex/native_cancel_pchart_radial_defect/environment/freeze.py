#!/usr/bin/env python3
"""Validate the actual source-bound receipts and freeze only this owned checkpoint."""
from pathlib import Path
import datetime, hashlib, json
root = Path(__file__).resolve().parents[1]
worktree = root.parents[2]
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def require(ok, why):
    if not ok:
        raise SystemExit(why)
modules = ['NativePChartRadialDefectTarget','NativePChartRadialDefect','Audit']
latest_names = ['NativePChartRadialDefectTarget-001.json','NativePChartRadialDefect-002.json','Audit-001.json']
require({p.stem for p in (root/'source').glob('*.lean')} == set(modules), 'Unexpected owned source set')
compiles = []
for module, name in zip(modules, latest_names):
    receipt_path = root/'build'/name
    rec = json.loads(receipt_path.read_text())
    source = root/'source'/f'{module}.lean'
    require(rec['module'] == module and rec['exit_code'] == 0 and not rec['timed_out'] and rec['error'] is None, f'Compile not clean: {module}')
    require(rec['source_sha256'] == rec['source_sha256_after'] == sha(source), f'Source changed: {module}')
    for path_key, hash_key in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment','environment_sha256'),('olean_path','olean_sha256')]:
        require(sha(rec[path_key]) == rec[hash_key], f'Receipt mismatch: {module} {path_key}')
    require(rec['source_snapshot_sha256'] == sha(source), f'Snapshot mismatch: {module}')
    compiles.append({'module':module,'receipt':str(receipt_path),'source':str(source),'source_sha256':sha(source),'olean':rec['olean_path'],'olean_sha256':rec['olean_sha256']})
inputs = json.loads((root/'environment/FROZEN_INPUTS.json').read_text())
for kind in ['source_identities','object_identities']:
    for item in inputs[kind]:
        require(sha(item['path']) == item['sha256'], f'Frozen input changed: {item["path"]}')
failed = json.loads((root/'build/NativePChartRadialDefect-001.json').read_text())
require(failed['exit_code'] != 0 and failed['source_snapshot_sha256'] == sha(failed['source_snapshot']), 'Missing failed attempt')
require(failed['log_sha256'] == sha(failed['log_path']), 'Failed log mismatch')
log = (root/'build/Audit-001.log').read_text()
for marker in ['MODULE\tNativePChartRadialDefectTarget\t6','MODULE\tNativePChartRadialDefect\t6','COUNT\t12','RADIAL_DEFECT_ALL_OWNED_STD3_SAFETY_PASS','RADIAL_DEFECT_EXACT_TARGET_AND_ORIGIN_EXAMPLES_PASS']:
    require(marker in log, f'Missing audit marker: {marker}')
require(log.count('EXAMPLE_STD3_SAFETY\t') == 2, 'Expected both exact examples')
selected = sorted(p for p in root.rglob('*') if p.is_file() and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.relative_to(root).parts and p.name != 'READY.json')
files = [str(p.relative_to(worktree)) for p in selected]
source_files = {str(p.relative_to(worktree)):sha(p) for p in sorted((root/'source').glob('*.lean'))}
record = {
 'task':'NATIVE-CANCEL-PCHART-RADIAL-DEFECT',
 'status':'AUTHOR_EXACT_ALL_POINT_TARGET_PROVED_ACTUAL435_ALL12_STD3_SAFETY_PASS',
 'scope':str(root), 'mathematical_authorship':'Codex native adaptation of reference all-point scalar derivative, arbitrary axis extension',
 'exact_targets':['Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefect.radialDefectTarget'],
 'public_producers': ['Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefect.'+n for n in ['radialDefectRate_zero','hasDerivAt_radialDefect','radialDefectTarget_holds','hasDerivAt_radialDefect_at_zero']],
 'full_targets_proved':True, 'origin_included':True, 'axis_unit_assumption':False,
 'desired_norm_derivative_assumed':False, 'source_bound_compiles':compiles,
 'owned_declarations':{'target':6,'main':6,'total':12}, 'exact_target_examples':2,
 'standard_axioms':['propext','Classical.choice','Quot.sound'],
 'safety':'PASS_ALL_NEW_OWNED_PRIVATE_GENERATED_AND_BOTH_EXACT_EXAMPLES',
 'proof_gate_run':True, 'failed_attempts_preserved':['build/NativePChartRadialDefect-001.json'],
 'files':files+[str((root/'READY.json').relative_to(worktree))],
 'file_sha256':{str(p.relative_to(worktree)):sha(p) for p in selected},
 'source_files':source_files,
 'owned_objects':[{'path':x['olean'],'sha256':x['olean_sha256']} for x in compiles],
 'actual_cancellation_flow_specialization_proved':False, 'rate_sign_or_lyapunov_inequality_proved':False,
 'finite_exit_proved':False, 'Good_or_cancellation_proved':False,
 'independent_review':'PENDING','human_expert':'NOT_REVIEWED','original_theorem':'NOT_COMPLETE',
 'no_git_state_ui_models_or_old_bank_build':True,
 'created_at':datetime.datetime.now(datetime.timezone.utc).isoformat()
}
(root/'READY.json').write_text(json.dumps(record,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':record['status'],'ready_sha256':sha(root/'READY.json'),'selected_files':len(record['files']),'owned_declarations':12,'exact_examples':2},ensure_ascii=False))
