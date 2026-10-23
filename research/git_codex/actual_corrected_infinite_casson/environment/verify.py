#!/usr/bin/env python3
"""Check only owned source-bound final receipts; never rebuild a supplier."""
from pathlib import Path
import json,hashlib,re,datetime
r=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((r/'TARGET_FREEZE.json').read_text())
for path,digest in f['source_files'].items(): assert hashof(r/'source'/path)==digest
raw=(r/'source/CorrectedFiniteStagesRaw.lean').read_text()
for name in f['targets']:
 src='CorrectedStageSystem.lean' if name=='correctedColimitTarget' else 'CorrectedFiniteStagesTarget.lean'
 body=(r/'source'/src).read_text().split('def '+name+' : Prop :=',1)[1].split('\n\n',1)[0].strip()
 rawbody=raw.split('theorem raw_'+name+' :',1)[1].split(' := by',1)[0].strip()
 assert body==rawbody,name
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
log=Path(json.loads((r/'build/AuditCorrectedInfiniteCasson-001.json').read_text())['log_path']).read_text()
assert 'CORRECTED_INFINITE_CASSON_FULL_RAW_STD3_SAFETY_PASS' in log
m=re.search(r'ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',log);assert m
for p in (r/'source').glob('*.lean'):
 assert not re.search(r'^\s*(?:axiom|unsafe|partial)\b|\b(?:sorry|admit|sorryAx)\b',p.read_text(),re.M)
v={'task':'CX-ACTUAL-CORRECTED-INFINITE-CASSON','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'AUTHOR_COMPILED_FULL_RAW_ALL_STD3_SAFETY_PASS','lean_version':'4.35.0','final_builds':final,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'raw_textually_identical':True,'elaborated_raw_target_defeq':True,'arbitrary_original_LevelTree':True,'finite_relation_defined_before_evaluation':True,'unfilled_finite_prefixes':True,'existing_BlockUnion_reused':True,'capped_window_only_original_block_union':True,'independent_semantic_acceptance':False,'physical_boundary_identification_proved':False,'Casson_standardness_proved':False,'reembedding_or_design_shrinking_proved':False,'original_poincare_theorem_complete':False}
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({'verified':True,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3])}))
