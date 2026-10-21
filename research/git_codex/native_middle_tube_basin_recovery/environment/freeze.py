#!/usr/bin/env python3
"""Freeze only actually checked recovery artifacts; never runs Git or a model."""
from pathlib import Path
import json,hashlib,datetime,re
root=Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ready=root/'READY.json'
assert not ready.exists(), 'Do not overwrite a frozen recovery'
provenance=json.loads((root/'snapshots/PROVENANCE.json').read_text())
assert sha(root/'snapshots/DS193-uncompiled-full-draft.lean.txt')==provenance['source_sha256']
assert sha(root/'snapshots/DS193-frozen-target.lean.txt')==provenance['target_sha256']
assert sha(root/'source/NativeMiddleTubeBasinTarget.lean')==provenance['target_sha256']=='4fc35d4501c34203b0da9abc80907faa7dfd702addf8f520dd3ea155a8edbd05'
assert sha(Path(provenance['source']))==provenance['source_sha256'], 'Original DS193 draft changed'
frozen=json.loads((root/'environment/FROZEN_INPUTS.json').read_text())
for item in frozen['source_identities']+frozen['object_identities']:
    assert sha(Path(item['path']))==item['sha256'], 'Frozen supplier changed: '+item['path']
modules=['NativeMiddleTubeBasinTarget','NativeMiddleTubeBasin','Audit']
assert set(p.name for p in (root/'source').glob('*.lean'))=={m+'.lean' for m in modules}
records=[]
for module in modules:
    source=root/'source'/(module+'.lean')
    receipts=sorted((root/'build').glob(module+'-*.json'));assert receipts
    receipt=receipts[-1];r=json.loads(receipt.read_text())
    assert r['exit_code']==0 and not r['timed_out']
    assert r['source_sha256']==r['source_sha256_after']==sha(source)
    for path_key,hash_key in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('olean_path','olean_sha256'),('environment','environment_sha256')]:
        p=Path(r[path_key]);assert p.is_absolute() and p.is_relative_to(root)
        assert sha(p)==r[hash_key], path_key+' mismatch'
    assert sha(Path(r['source_snapshot']))==sha(source)
    assert Path(r['environment'])==root/'environment/environment.json'
    log=Path(r['log_path']).read_text()
    assert not re.search(r'(?im)(error:|warning:|BUILD_TIMEOUT)',log)
    records.append({'module':module,'receipt':str(receipt),'source':str(source),'source_sha256':sha(source),'olean':r['olean_path'],'olean_sha256':r['olean_sha256']})
gate=Path(json.loads(Path(records[-1]['receipt']).read_text())['log_path']).read_text()
for marker in ['DS193_ALL_OWNED_STD3_SAFETY_PASS','DS193_EXACT_SHEET_INVERSE_AND_CLOSED_TUBE_BASIN_PROOF','COUNT\t11','MODULE\tNativeMiddleTubeBasin\t3','MODULE\tNativeMiddleTubeBasinTarget\t8','EXACT_EXAMPLE_STD3_SAFETY\tPoincare4D.NativeRelativeCriticalSwap.exact_basin_example','EXACT_EXAMPLE_STD3_SAFETY\tPoincare4D.NativeRelativeCriticalSwap.exact_sheet_inverse_example']:
    assert marker in gate, 'Missing actual gate marker: '+marker
assert (root/'REPORT.md').is_file() and 'NOT_COMPLETE' in (root/'REPORT.md').read_text()
files=sorted(p for p in root.rglob('*') if p.is_file() and not p.is_relative_to(root/'objects') and '__pycache__' not in p.parts and p!=ready)
relative=lambda p:str(p.relative_to(worktree))
data={'task':'DS193-NATIVE-MIDDLE-TUBE-BASIN-RECOVERY','status':'AUTHOR_EXACT_TARGETS_PROVED_ACTUAL435_ALL11_STD3_SAFETY_PASS','scope':str(root),'mathematical_authorship':{'initial_uncompiled_draft':'DeepSeek DS193','checked_recovery':'Codex','public_sheet_geometry_helpers':'Claude CancelHdB','sheet_neighborhood':'DeepSeek DS192'},'process_check_before_math':provenance['process_check'],'original_target_unchanged':True,'target_source_sha256':provenance['target_sha256'],'exact_targets':['Poincare4D.NativeRelativeCriticalSwap.NativeMiddleTubeBasinTargets.nativeMiddleTubeSheetInverseTarget','Poincare4D.NativeRelativeCriticalSwap.NativeMiddleTubeBasinTargets.nativeMiddleTubeBasinTarget'],'public_producers':['Poincare4D.NativeRelativeCriticalSwap.NativeMiddleTubeBasinTargets.nativeMiddleTubeSheetInverseTarget_proof','Poincare4D.NativeRelativeCriticalSwap.NativeMiddleTubeBasinTargets.nativeMiddleTubeBasinTarget_proof'],'full_targets_proved':True,'source_bound_compiles':records,'owned_declarations':{'target':8,'main':3,'total':11},'exact_target_examples':2,'standard_axioms':['propext','Classical.choice','Quot.sound'],'safety':'PASS_ALL_NEW_OWNED_AND_BOTH_EXACT_EXAMPLES','proof_gate_run':True,'original_draft_snapshot_sha256':provenance['source_sha256'],'source_files':{relative(Path(r['source'])):r['source_sha256'] for r in records},'files':[relative(p) for p in files]+[relative(ready)],'file_sha256':{relative(p):sha(p) for p in files},'owned_objects':[{'path':r['olean'],'sha256':r['olean_sha256']} for r in records],'new_FullConsts_or_Good_proved':False,'modified_field_escape_proved':False,'cancellation_proved':False,'independent_review':'PENDING','human_expert':'NOT_REVIEWED','original_theorem':'NOT_COMPLETE','no_git_state_ui_models_or_old_bank_build':True,'created_at':datetime.datetime.now(datetime.timezone.utc).isoformat()}
ready.write_text(json.dumps(data,indent=2)+'\n')
print(str(ready));print('sha256='+sha(ready));print('selected_files='+str(len(data['files'])))
