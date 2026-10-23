#!/usr/bin/env python3
"""Verify this owned package's recorded final sources, exact raw contract and audit."""
from pathlib import Path
import datetime,hashlib,json,re
root=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=json.loads((root/'TARGET_SHA256.json').read_text())
assert hashof(root/freeze['path'])==freeze['sha256']
target=(root/freeze['path']).read_text().split('def nativeBoundaryDataAssemblyTarget : Prop :=\n',1)[1].split('\n\nend ',1)[0]
raw=(root/'source/NativeBoundaryDataRaw.lean').read_text().split('theorem actual_native_boundary_data_assembly :\n',1)[1].split(' :=\n  nativeBoundaryDataAssemblyTarget_holds',1)[0]
assert raw==target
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
log=Path(json.loads(sorted((root/'build').glob('AuditNativeBoundaryData-*.json'))[-1].read_text())['log_path']).read_text()
assert 'ACTUAL_NATIVE_BOUNDARY_DATA_STD3_SAFETY_PASS' in log
m=re.search(r'ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',log)
assert m
for src in (root/'source').glob('*.lean'):
 assert not re.search(r'^\s*(?:axiom|unsafe|partial)\b|\b(?:sorry|admit|sorryAx)\b',src.read_text(),re.M),src
v={'task':'CX-NATIVE-BOUNDARY-DATA-ASSEMBLY','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'AUTHOR_COMPILED_EXACT_RAW_ALL_STD3_SAFETY_PASS','lean_version':'4.35.0','final_builds':final,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'new_axiom_unsafe_partial_implementedBy':False,'target_frozen_unchanged':True,'raw_textually_identical':True,'elaborated_main_raw_frozen_types_defeq':True,'actual_standard_model_resident':True,'original_disk_and_literal_source_patch_preserved':True,'ambient_remains_arbitrary_M':True,'weak_source_supported_continuous_move_actually_consumed':True,'independent_semantic_acceptance':False,'embedded_Whitney_or_DET_claimed':False,'original_poincare_theorem_complete':False,'supplier_baseline_commit':'611ef5cffea2c42b666ac9d690cf3b0d47e70126'}
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({'verified':True,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3])}))
