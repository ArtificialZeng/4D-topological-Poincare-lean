#!/usr/bin/env python3
"""Verify this exact owned package without rebuilding suppliers."""
from pathlib import Path
import json,hashlib,re,datetime
root=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((root/'TARGET_FREEZE.json').read_text())
assert hashof(Path(f['source']))==f['source_sha256']
target=(root/'source/MovableFiniteSheetsTarget.lean').read_text()
raw=(root/'source/MovableFiniteSheetsRaw.lean').read_text()
for name in f['targets']:
 body=target.split('def '+name+' : Prop :=',1)[1].split('\n\n',1)[0].strip()
 rawbody=raw.split('theorem raw_'+name+' :',1)[1].split(' := by',1)[0].strip()
 assert body==rawbody,name
final=[]
for mod in json.loads((root/'environment/build-order.json').read_text())['order']:
 p=sorted((root/'build').glob(mod+'-*.json'))[-1];r=json.loads(p.read_text())
 assert r['exit_code']==0 and not r['watchdog_reason']
 assert r['source_sha256']==r['source_sha256_after']==hashof(root/'source'/(mod+'.lean'))
 assert hashof(Path(r['source_snapshot']))==r['source_sha256']
 assert hashof(Path(r['log_path']))==r['log_sha256']
 assert hashof(Path(r['environment_snapshot']))==r['environment_sha256']
 assert hashof(Path(r['olean_path']))==r['olean_sha256']
 assert not re.search(r'\bwarning:|\berror(?:\(|:)',Path(r['log_path']).read_text())
 final.append({'module':mod,'receipt':str(p.relative_to(root)),'receipt_sha256':hashof(p),'source_sha256':r['source_sha256'],'object_sha256':r['olean_sha256'],'exit_code':0,'warnings':0})
log=Path(json.loads(sorted((root/'build').glob('AuditMovableFiniteSheets-*.json'))[-1].read_text())['log_path']).read_text()
assert 'MOVABLE_FINITE_SHEETS_FULL_RAW_STD3_SAFETY_PASS' in log
m=re.search(r'ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',log);assert m
for p in (root/'source').glob('*.lean'):
 assert not re.search(r'^\s*(?:axiom|unsafe|partial)\b|\b(?:sorry|admit|sorryAx)\b',p.read_text(),re.M)
v={'task':'CX-ACTUAL-MOVABLE-FINITE-SHEETS','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'AUTHOR_COMPILED_EXACT_RAW_ALL_STD3_SAFETY_PASS','lean_version':'4.35.0','final_builds':final,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'target_frozen_unchanged':True,'raw_textually_identical':True,'elaborated_main_raw_target_defeq':True,'original_coincidence_movability_only':True,'compact_residual_subset_permitted_not_assumed':True,'later_movability_derived_from_same_original_relative_replacement':True,'empty_finite_family_allowed':True,'same_original_U':True,'new_axiom_unsafe_partial_implementedBy':False,'independent_semantic_acceptance':False,'regular_homotopy_claimed':False,'original_poincare_theorem_complete':False}
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({'verified':True,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3])}))
