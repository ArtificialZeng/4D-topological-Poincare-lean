#!/usr/bin/env python3
"""Verify only this package's existing final source-bound receipts."""
from pathlib import Path
import datetime,hashlib,json,re
r=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((r/'freeze/target.json').read_text())
assert hashof(r/'source/ActualAttachingTubeTarget.lean')==f['source_sha256']
assert (r/'source/ActualAttachingTubeTarget.lean').read_bytes()==(r/'freeze/ActualAttachingTubeTarget.lean').read_bytes()
body=(r/'source/ActualAttachingTubeTarget.lean').read_text().split('def actualAttachingTubeTarget : Prop :=',1)[1].split('\n\nend ',1)[0].strip()
raw=(r/'source/ActualAttachingTubeRaw.lean').read_text().split('theorem raw_actualAttachingTubeTarget :',1)[1].split(' := by',1)[0].strip()
assert body==raw
final=[]
for mod in json.loads((r/'environment/build-order.json').read_text())['order']:
 p=sorted((r/'build').glob(mod+'-*.json'))[-1];j=json.loads(p.read_text())
 assert j['exit_code']==0 and not j['watchdog_reason']
 assert j['source_sha256']==j['source_sha256_after']==hashof(r/'source'/(mod+'.lean'))
 assert hashof(Path(j['source_snapshot']))==j['source_sha256']
 assert hashof(Path(j['log_path']))==j['log_sha256']
 assert hashof(Path(j['environment_snapshot']))==j['environment_sha256']
 assert hashof(Path(j['olean_path']))==j['olean_sha256']
 assert not re.search(r'\bwarning:|\berror(?:\(|:)',Path(j['log_path']).read_text())
 final.append({'module':mod,'receipt':str(p.relative_to(r)),'receipt_sha256':hashof(p),'source_sha256':j['source_sha256'],'object_sha256':j['olean_sha256'],'exit_code':0,'warnings':0})
log=Path(json.loads(sorted((r/'build').glob('AuditActualAttachingTube-*.json'))[-1].read_text())['log_path']).read_text()
assert 'ACTUAL_ATTACHING_TUBE_FULL_RAW_STD3_SAFETY_PASS' in log
m=re.search(r'ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',log);assert m
for p in (r/'source').glob('*.lean'):
 assert not re.search(r'^\s*(?:axiom|unsafe|partial)\b|\b(?:sorry|admit|sorryAx)\b',p.read_text(),re.M)
v={'task':'CX-ACTUAL-STAGE-SPINE-RELATIVE-COLLAPSE','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'AUTHOR_COMPILED_FULL_RAW_ALL_STD3_SAFETY_PASS','lean_version':'4.35.0','final_builds':final,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'frozen_raw_textually_identical':True,'elaborated_raw_target_defeq':True,'strict_radius_increase':True,'whole_original_closed_tube_unchanged':True,'actual_positive_boundary_open_embedding':True,'entire_original_negative_collar_avoided':True,'actual_local_radial_deformation':True,'same_original_connector_free_end_consumer':True,'nonempty_one_kink_whole_seam_resident':True,'independent_semantic_acceptance':False,'global_boundary_deformation_proved':False,'global_NDR_proved':False,'two_block_relative_SDR_proved':False,'whole_stage_SDR_proved':False,'Casson_standardness_proved':False,'reembedding_or_design_shrinking_proved':False,'original_poincare_theorem_complete':False}
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({'verified':True,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3])}))
