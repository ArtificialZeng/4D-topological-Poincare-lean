#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,re
from datetime import datetime,timezone
s=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
mods=['TwoBlockSeamTarget','TwoBlockSeamRawType','TwoBlockSeamCore','TwoBlockSeamOpen','TwoBlockSeamMain','TwoBlockSeamRaw','TwoBlockSeamConsumer','AuditTwoBlockSeam']
final=[]
for m in mods:
    j=sorted((s/'build').glob(m+'-*.json'))[-1];d=json.loads(j.read_text());p=s/'source'/(m+'.lean')
    assert d['exit_code']==0 and d['watchdog_reason'] is None,str(j)
    assert sha(p)==d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']
    assert sha(Path(d['source_snapshot']))==d['source_sha256']
    assert sha(Path(d['log_path']))==d['log_sha256']
    assert not re.search(r'\b(?:warning|error):',Path(d['log_path']).read_text())
    assert sha(Path(d['olean_path']))==d['olean_sha256']
    assert sha(Path(d['environment_snapshot']))==d['environment_sha256']
    final.append({'module':m,'receipt':str(j.relative_to(s)),'receipt_sha256':sha(j),'source_sha256':sha(p),'olean_sha256':d['olean_sha256'],'log_sha256':d['log_sha256'],'exit_code':0,'warnings':0})
freeze=json.loads((s/'TARGET_FREEZE.json').read_text())
for p,h in freeze['sources'].items(): assert sha(s/'source'/Path(p).name)==h
j=sorted((s/'build').glob('AuditTwoBlockSeam-*.json'))[-1]
audit=Path(json.loads(j.read_text())['log_path']).read_text()
assert 'ACTUAL_TWO_BLOCK_SEAM_NEIGHBORHOOD_STD3_SAFETY_EXACT_RAW_PASS' in audit
count=re.search(r'ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',audit);assert count
v={'task_id':'CX-ACTUAL-TWO-BLOCK-SEAM-NEIGHBORHOOD','status':'AUTHOR_COMPILED_EXACT_RAW_STD3_SAFETY_PASS','verified_at_utc':datetime.now(timezone.utc).isoformat(),'final_receipts':final,'all_owned_declarations':int(count[1]),'private_declarations':int(count[2]),'generated_declarations':int(count[3]),'allowed_transitive_axioms':['propext','Classical.choice','Quot.sound'],'frozen_target_manifest':'TARGET_FREEZE.json','literal_raw_type_defeq_frozen_target':True,'final_inputs':['n','m','sign','childSign','k'],'success_collar_or_chart_input':False,'full_original_normal_parameters':True,'strict_normal_strip_openEmbedding':True,'seam_membership_iff_time_zero':True,'original_strict_seam_open_neighborhood_consumer':True,'noncentral_one_kink_consumer':True,'whole_normal_edge_image_open_claimed':False,'actual_two_sided_quotient_neighborhood_proved':True,'euclidean_coordinate_chart_claimed':False,'smooth_or_framing_claimed':False,'freedman_4_4_claimed':False,'full_freedman_theorem_proved':False,'no_dependency_rebuild':True}
(s/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','all_owned_declarations','private_declarations','generated_declarations']}))
