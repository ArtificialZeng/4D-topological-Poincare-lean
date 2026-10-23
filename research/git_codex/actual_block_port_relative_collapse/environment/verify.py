#!/usr/bin/env python3
"""Validate source-bound final receipts; no Lean rebuild and no supplier mutation."""
from pathlib import Path
import hashlib, json, re
from datetime import datetime, timezone
s=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
mods=['BlockPortCollapseTarget','BlockPortCollapseCore','BlockPortCollapseMain','BlockPortCollapseRaw','BlockPortCollapseConsumer','AuditBlockPortCollapse']
final=[]
for m in mods:
    paths=sorted((s/'build').glob(m+'-*.json'))
    j=paths[-1]; d=json.loads(j.read_text()); source=s/'source'/(m+'.lean')
    assert d['exit_code']==0 and d['watchdog_reason'] is None, str(j)
    assert sha(source)==d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']
    assert sha(Path(d['source_snapshot']))==d['source_sha256']
    log=Path(d['log_path']); text=log.read_text()
    assert sha(log)==d['log_sha256'] and not re.search(r'\b(?:warning|error):',text)
    assert sha(Path(d['olean_path']))==d['olean_sha256']
    assert sha(Path(d['environment_snapshot']))==d['environment_sha256']
    final.append({'module':m,'receipt':str(j.relative_to(s)),'receipt_sha256':sha(j),
      'source_sha256':sha(source),'olean_sha256':d['olean_sha256'],'log_sha256':sha(log),
      'exit_code':0,'warnings':0,'source_and_snapshot_match':True})
freeze=json.loads((s/'freeze/SHA256.json').read_text())
for name,h in freeze.items():
    assert sha(s/'source'/name)==h==sha(s/'freeze'/name)
audit=(s/'build/AuditBlockPortCollapse-002.log').read_text()
assert 'ACTUAL_BLOCK_PORT_RELATIVE_COLLAPSE_STD3_SAFETY_EXACT_RAW_PASS' in audit
count=re.search(r'ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',audit)
assert count
suppliers=[]
for scope,m in [('actual_relative_mapping_cylinder_collapse','RelativeCylinderQuotient'),('actual_attaching_core_ndr','AttachingCoreNDRMain'),('actual_kinky_block_mapping_cylinder','KinkyBlockCylinderMain')]:
    p=s.parent/scope; j=sorted((p/'build').glob(m+'-*.json'))[-1]; d=json.loads(j.read_text())
    assert d['exit_code']==0
    assert sha(p/'source'/(m+'.lean'))==d['source_sha256']
    suppliers.append({'scope':scope,'module':m,'receipt':str(j),'receipt_sha256':sha(j),'source_sha256':d['source_sha256'],'object_sha256':d['olean_sha256'],'exit_code':0})
v={'task_id':'CX-ACTUAL-BLOCK-PORT-RELATIVE-COLLAPSE','status':'AUTHOR_COMPILED_EXACT_RAW_STD3_SAFETY_PASS','verified_at_utc':datetime.now(timezone.utc).isoformat(),'lean_version':'4.35.0 official pinned toolchain','final_receipts':final,'supplier_receipts':suppliers,'all_owned_declarations':int(count[1]),'private_declarations':int(count[2]),'generated_declarations':int(count[3]),'allowed_transitive_axioms':['propext','Classical.choice','Quot.sound'],'rejected_owned_forms':['axiom','unsafe','partial','implementedBy'],'literal_raw_type_defeq_frozen_target':True,'freeze':freeze,'failed_attempts_preserved':['build/AuditBlockPortCollapse-001.json'],'failure_note':'Audit001 required its own command-only module to contain a mathematical declaration; fixed bookkeeping check only. All mathematical source first attempts passed.','no_dependency_rebuild':True,'supplier_git_commits':{'actual_attaching_core_ndr':'9c0060d970fede1257de0b19be44a95cf622b672','actual_relative_mapping_cylinder_collapse':'b3347a6179dd825000acef8b9520c5e35e14d189','actual_kinky_block_mapping_cylinder':'dbd9f7237b4abe6dd075ef2f7838fe348f081f9b'},'final_original_inputs':['n','sign','k'],'ndr_assumed_in_final_target':False,'scope_is_single_port':True,'whole_negative_face_fixed_claimed':False,'multi_block_seam_compatibility_claimed':False,'independent_review_performed':False,'full_freedman_theorem_proved':False}
(s/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({'status':v['status'],'final_modules':len(final),'owned':v['all_owned_declarations'],'private':v['private_declarations'],'generated':v['generated_declarations']}))
