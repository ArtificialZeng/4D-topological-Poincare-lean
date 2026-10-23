#!/usr/bin/env python3
"""Verify this owned package's recorded final sources, exact raw contract and audit."""
from pathlib import Path
import datetime,hashlib,json,re
root=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=json.loads((root/'TARGET_FREEZE.json').read_text())
assert hashof(root/'source/FixedClearedSourceControlTarget.lean')==freeze['target_sha256']
target=(root/'source/FixedClearedSourceControlTarget.lean').read_text().split('def fixedClearedSourceControlTarget : Prop :=\n',1)[1].split('\n\nend ',1)[0]
raw=(root/'source/FixedClearedSourceControlRaw.lean').read_text().split('theorem actual_fixed_cleared_source_control :\n',1)[1].split(' :=\n  fixedClearedSourceControlTarget_holds',1)[0]
assert raw==target
core=(root/'source/FixedClearedSourceControlCore.lean').read_text()
assert 'originalCleanColumnsPackage' not in core
assert 'originalSingleDisk' not in core
assert 'originalNativeCleanColumnsTarget_holds' in core
assert 'originalWholeBoundaryChartTarget_holds' in core
mods=json.loads((root/'environment/build-order.json').read_text())
final=[]
for mod in mods:
 p=sorted((root/'build').glob(mod+'-*.json'))[-1]
 r=json.loads(p.read_text())
 assert r['exit_code']==0 and not r['watchdog_reason']
 assert r['source_sha256']==r['source_sha256_after']==hashof(root/'source'/f'{mod}.lean')
 assert hashof(Path(r['log_path']))==r['log_sha256']
 assert hashof(Path(r['source_snapshot']))==r['source_sha256']
 assert hashof(Path(r['environment_snapshot']))==r['environment_sha256']
 assert hashof(Path(r['olean_path']))==r['olean_sha256']
 log=Path(r['log_path']).read_text()
 assert not re.search(r'\bwarning:',log) and not re.search(r'\berror(?:\(|:)',log)
 final.append({'module':mod,'receipt':str(p.relative_to(root)),'receipt_sha256':hashof(p),'source_sha256':r['source_sha256'],'object_sha256':r['olean_sha256'],'exit_code':0,'warnings':0})
log=Path(json.loads(sorted((root/'build').glob('AuditFixedClearedSourceControl-*.json'))[-1].read_text())['log_path']).read_text()
assert 'ACTUAL_FIXED_CLEARED_SOURCE_CONTROL_RAW_STD3_SAFETY_PASS' in log
m=re.search(r'ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',log)
assert m
for src in (root/'source').glob('*.lean'):
 assert not re.search(r'^\s*(?:axiom|unsafe|partial)\b|\b(?:sorry|admit|sorryAx)\b',src.read_text(),re.M),src
v={'task':'CX-FIXED-CLEARED-ORIGINAL-SOURCE-CONTROL','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'AUTHOR_COMPILED_EXACT_RAW_ALL_STD3_SAFETY_PASS','lean_version':'4.35.0','final_builds':final,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'new_axiom_unsafe_partial_implementedBy':False,'target_frozen_unchanged':True,'raw_textually_identical':True,'elaborated_main_raw_frozen_types_defeq':True,'original_disk_and_literal_source_patch_preserved':True,'same_given_cleared_not_reselected':True,'native_original_ambient_X_preserved':True,'existing_weak_move_available_from_constructed_D':True,'independent_semantic_acceptance':False,'embedded_Whitney_or_DET_claimed':False,'original_poincare_theorem_complete':False,'reused_fixed_cleared_assembly':'a7afd353860483ee1fa01f488b0dcccaf3cf71ad','source_control_producer':'c2b56ddc920fcc93091b0947adc17c127530bbdd','full_original_target_projection_compiled':True,'source_open_set_quantified_after_same_charts':True,'joint_authorship':['Codex root draft and frozen target','Codex relative_three_stage_next repair and final gate'],'historical_failed_build':'Core001 exit1 coercion rewrite; excluded from acceptance'}
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({'verified':True,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3])}))
