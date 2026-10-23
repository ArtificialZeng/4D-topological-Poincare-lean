#!/usr/bin/env python3
"""Verify only this package's existing final source-bound receipts."""
from pathlib import Path
import datetime,hashlib,json,re
r=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for mod,name,freeze in [('MultiportNDRTarget','actualMultiportCoreNDRTarget','target.json'),('MultiportBlockTarget','actualMultiportBlockCollapseTarget','block-target.json')]:
 f=json.loads((r/'freeze'/freeze).read_text())
 assert hashof(r/'source'/(mod+'.lean'))==f['source_sha256']
 assert (r/'source'/(mod+'.lean')).read_bytes()==(r/'freeze'/(mod+'.lean')).read_bytes()
 body=(r/'source'/(mod+'.lean')).read_text().split('def '+name+' : Prop :=',1)[1].split('\n\nend ',1)[0].strip()
 raw=(r/'source/MultiportNDRRaw.lean').read_text().split('theorem raw_'+name+' :',1)[1].split(' := by',1)[0].strip()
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
log=Path(json.loads(sorted((r/'build').glob('AuditMultiportNDR-*.json'))[-1].read_text())['log_path']).read_text()
assert 'ACTUAL_MULTIPORT_CORE_NDR_FULL_RAW_STD3_SAFETY_PASS' in log
m=re.search(r'ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',log);assert m
for p in (r/'source').glob('*.lean'):
 assert not re.search(r'^\s*(?:axiom|unsafe|partial)\b|\b(?:sorry|admit|sorryAx)\b',p.read_text(),re.M)
v={'task':'CX-ACTUAL-MULTIPORT-CORE-NDR','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'AUTHOR_COMPILED_FULL_RAW_ALL_STD3_SAFETY_PASS','lean_version':'4.35.0','final_builds':final,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'frozen_raw_textually_identical':True,'elaborated_raw_target_defeq':True,'actual_global_multiport_NDRData_proved':True,'same_original_all_ports_and_closed_radii':True,'empty_family_distance_one_motion_identity':True,'actual_block_all_port_strong_deformation':True,'original_core_zero_set_exact':True,'whole_original_closed_tube_normal_formula':True,'global_distance_continuity':True,'global_motion_continuity':True,'compact_support_avoids_whole_negative_collar':True,'boundary_NDR_fixes_whole_negative_collar':True,'block_collapse_fixes_whole_negative_face':False,'nonempty_one_kink_resident':True,'independent_semantic_acceptance':False,'two_block_Stage_seam_compatible_SDR_proved':False,'whole_stage_SDR_proved':False,'Casson_standardness_proved':False,'reembedding_or_design_shrinking_proved':False,'original_poincare_theorem_complete':False}
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({'verified':True,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3])}))
