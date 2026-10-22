#!/usr/bin/env python3
"""Check final packet coverage, exact hashes, receipts and scope isolation."""
import datetime, hashlib, json, pathlib
root=pathlib.Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
manifest=read(root/'ARTIFACTS.json')
assert manifest['scope']==str(root) and manifest['commit_sha'] is None and manifest['no_git_used']
expected=set()
for item in manifest['files']:
    p=worktree/item['path'];assert p.is_relative_to(root),p
    assert p.is_file() and sha(p)==item['sha256'],p
    expected.add(p)
excluded={root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'}
actual=set(p for p in root.rglob('*')if p.is_file() and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts and p not in excluded)
assert actual==expected,{'extra':sorted(str(p)for p in actual-expected),'missing':sorted(str(p)for p in expected-actual)}
assert set(manifest['commit_paths'])=={str(p.relative_to(worktree))for p in expected|excluded}
for item in manifest['objects_not_requested_for_commit']:
    p=pathlib.Path(item['path']);assert p.is_relative_to(root/'objects') and not p.is_symlink() and sha(p)==item['sha256'],p
v=read(root/'build/verification.json');assert v['status']=='PASS'
assert set(v['current_successful_receipts'])=={p.stem for p in (root/'source').glob('*.lean')}
assert v['owned_declaration_count']==sum(v['module_counts'].values())
assert v['owned_declaration_count']>0 and v['owned_module_count']==13
for module,item in v['current_successful_receipts'].items():
    p=pathlib.Path(item['receipt']);r=read(p)
    assert sha(p)==item['receipt_sha256'] and r['exit_code']==0
    assert sha(root/'source'/(module+'.lean'))==r['source_sha256']==item['source_sha256']
    assert sha(pathlib.Path(r['olean_path']))==r['olean_sha256']==item['olean_sha256']
for filename, module in [('TARGET_FREEZE.json','VariableRateTarget'),('SPEED_TARGET_FREEZE.json','VariableRateSpeedTarget')]:
    freeze=read(root/filename)
    assert freeze['source_sha256']==sha(root/'source'/(module+'.lean'))
    frec=read(pathlib.Path(freeze['target_receipt']))
    assert frec['exit_code']==0 and sha(pathlib.Path(freeze['target_receipt']))==freeze['target_receipt_sha256']
for name in ['PROVENANCE.json','HANDOFF_FINAL.json']:
    d=read(root/name)
    assert d['remaining_gap_for_frozen_targets'] is None and not d['temporary_core_hypotheses']
    assert d['remaining_application_gap']['status']=='OPEN' and d['commit_sha'] is None
    for key in ['verification','report']:
        item=d[key];assert sha(pathlib.Path(item['path']))==item['sha256']
    assert d['owned_receipts']==v['current_successful_receipts']
p=read(root/'PROVENANCE.json');h=read(root/'HANDOFF_FINAL.json')
assert sha(root/'PROVENANCE.json')==h['provenance']['sha256']
assert p['audit_counts']['owned_declaration_count']==v['owned_declaration_count']
assert sha(root/'TARGET_FREEZE.json')==p['target_freeze']['sha256']
assert sha(root/'SPEED_TARGET_FREEZE.json')==p['speed_target_freeze']['sha256']
for item in p['checkpoints']:
    assert sha(pathlib.Path(item['path']))==item['sha256']
for item in p['named_original_apis']:
    assert sha(pathlib.Path(item['path']))==item['sha256']
log=(root/'build/AuditVariableRate-001.log').read_text()
assert 'VARIABLE_RATE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
assert 'VARIABLE_RATE_EXACT_RAW_CP1_CP2_AND_EXPANDED_ORIGINAL_CONSUMERS_PASS' in log
assert 'VARIABLE_RATE_BOTH_UNCHANGED_REUSED_PATH_MODULES_STD3_SAFETY_PASS' in log
assert p['reused_path_modules_std3_safety'] == v['reused_path_modules_std3_safety']
for key in ['required_unchanged_supplier_compiles', 'metadata_failure_receipts']:
    for item in p[key]:assert sha(pathlib.Path(item['path']))==item['sha256']
result={'kind':'final_packet_metadata_verification_not_a_compiler_receipt','status':'PASS','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checker':str(pathlib.Path(__file__)),'checker_sha256':sha(pathlib.Path(__file__)),'manifest_sha256':sha(root/'ARTIFACTS.json'),'files_checked':len(expected),'owned_declaration_count':v['owned_declaration_count'],'all_receipts_and_scope_coverage':'PASS','remaining_gap_for_frozen_targets':None,'remaining_application_gap':'OPEN: selected-pair continuous level path and normalized original-field band placement for selected critical pair; full model balls and protected family/basin','commit_sha':None}
(root/'build/PACKET_CHECK.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
