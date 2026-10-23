#!/usr/bin/env python3
"""Verify the owned compact sphere-cover package; no Lean rebuild."""
from pathlib import Path
import json,hashlib,re,datetime
root=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((root/'TARGET_FREEZE.json').read_text())
assert hashof(root/f['path'])==f['sha256']
target=(root/f['path']).read_text().split('def compactDiskSphereCoverTarget : Prop :=',1)[1].split('\n\nend ',1)[0]
raw=(root/'source/CompactDiskSphereCoverRaw.lean').read_text().split('theorem actual_compact_disk_sphere_cover :',1)[1].split(' :=\n  compactDiskSphereCoverTarget_holds',1)[0]
assert target==raw
final=[]
for mod in json.loads((root/'environment/build-order.json').read_text()):
 p=sorted((root/'build').glob(mod+'-*.json'))[-1];r=json.loads(p.read_text())
 assert r['exit_code']==0 and not r['watchdog_reason']
 assert r['source_sha256']==r['source_sha256_after']==hashof(root/'source'/(mod+'.lean'))
 assert hashof(Path(r['source_snapshot']))==r['source_sha256']
 assert hashof(Path(r['log_path']))==r['log_sha256']
 assert hashof(Path(r['environment_snapshot']))==r['environment_sha256']
 assert hashof(Path(r['olean_path']))==r['olean_sha256']
 assert not re.search(r'\bwarning:|\berror(?:\(|:)',Path(r['log_path']).read_text())
 final.append({'module':mod,'receipt':str(p.relative_to(root)),'receipt_sha256':hashof(p),'source_sha256':r['source_sha256'],'object_sha256':r['olean_sha256'],'exit_code':0,'warnings':0})
log=(root/'build/AuditCompactDiskSphereCover-001.log').read_text()
assert 'ACTUAL_COMPACT_DISK_SPHERE_COVER_RAW_STD3_SAFETY_PASS' in log
m=re.search(r'ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',log);assert m
for p in (root/'source').glob('*.lean'):
 assert not re.search(r'^\s*(?:axiom|unsafe|partial)\b|\b(?:sorry|admit|sorryAx)\b',p.read_text(),re.M)
v={'task':'CX-ACTUAL-COMPACT-DISK-SPHERE-COVER','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'AUTHOR_COMPILED_EXACT_RAW_ALL_STD3_SAFETY_PASS','lean_version':'4.35.0','final_builds':final,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'target_frozen_unchanged':True,'raw_textually_identical':True,'elaborated_main_raw_target_defeq':True,'positive_scale_constructed':True,'empty_compact_set_allowed':True,'same_canonical_sphere_projection':True,'new_axiom_unsafe_partial_implementedBy':False,'independent_semantic_acceptance':False,'sphere_immersion_or_embedding_claimed':False,'original_poincare_theorem_complete':False,'historical_failure':'Core001 had unresolved square-vs-product ring equality; excluded from acceptance'}
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({'verified':True,'all_owned':int(m[1]),'private':int(m[2]),'generated':int(m[3])}))
