#!/usr/bin/env python3
"""Verify source-bound official receipts, then create an immutable host-commit manifest."""
import pathlib, hashlib, json, re, datetime, subprocess
R=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
modules=['ActualSelfPairsTarget','LocalSelfPairGeometry','TransverseSelfPairGeometry','ActualSelfPairsFinal','ActualSelfPairsConsumer','AuditActualSelfPairs']
checks=[]
for m in modules:
    src=R/'source'/f'{m}.lean'
    rs=sorted((R/'build').glob(f'{m}-*.json'))
    p=next(p for p in reversed(rs) if json.loads(p.read_text())['exit_code']==0)
    a=json.loads(p.read_text())
    assert a['source_sha256']==a['source_sha256_after']==sha(src), (m,'source changed')
    assert sha(pathlib.Path(a['source_snapshot']))==a['source_snapshot_sha256']==sha(src)
    assert sha(pathlib.Path(a['log_path']))==a['log_sha256']
    assert sha(pathlib.Path(a['olean_path']))==a['olean_sha256']
    assert sha(pathlib.Path(a['environment']))==a['environment_sha256']==a['environment_sha256_after']
    assert sha(pathlib.Path(a['environment_snapshot']))==a['environment_sha256']
    assert a['watchdog_reason'] is None
    text=src.read_text()
    assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',text), (m,'placeholder token')
    assert not re.search(r'^\s*axiom\s',text,re.M), (m,'axiom declaration')
    checks.append({'module':m,'receipt':str(p.relative_to(R)),'receipt_sha256':sha(p),'source_sha256':sha(src),'olean_sha256':a['olean_sha256'],'warning_count':pathlib.Path(a['log_path']).read_text().count('warning:')})
f=json.loads((R/'TARGET_FREEZE.json').read_text())
assert sha(R/f['target_source'])==f['sha256']
audit=(R/'build/AuditActualSelfPairs-001.log').read_text()
assert 'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in audit
count=int(re.search(r'^COUNT\t(\d+)$',audit,re.M).group(1))
assert count==37
version=subprocess.check_output([json.loads((R/'environment/environment.json').read_text())['lean'],'--version'],text=True).strip()
record={'task':'CX-CODEX2-ACTUAL-IMMERSION-SELF-PAIRS','at':now,'status':'AUTHOR_VERIFIED_READY_FOR_ROOT_REVIEW','official_lean':version,'frozen_raw_target_unchanged':True,'exact_original_consumer_compiled':True,'all_owned_std3_safety':'PASS','owned_logical_declaration_count':count,'owned_logical_modules':5,'gate_module':'AuditActualSelfPairs','allowed_axioms':['propext','Classical.choice','Quot.sound'],'human_semantic_expert_review':'NOT_REVIEWED','formal_original_freedman_theorem_complete':False,'no_git_operations':True,'no_dependency_rebuild':True,'receipts':checks,'honest_remaining':['Construction of NativeSelfTransverse on the produced original immersion','Triple-point avoidance','Framed Whitney disks and actual global whisker/group-ring comparison','Whitney moves, DET, final Freedman assembly']}
(R/'FINAL_VERIFICATION.json').write_text(json.dumps(record,indent=2)+'\n')
hand={'task':record['task'],'status':'SUBMITTED_AUTHOR_VERIFIED','at':now,'scope':str(R),'commit_sha':None,'commit_note':'No Git operations authorized for this writer; root owns guarded host commit','entry_module':'ActualSelfPairsConsumer','namespace':'Poincare4D.ActualImmersionSelfPairs','exact_exports':['uniformSeparationTarget_holds','compactSelfPairsTarget_holds','finiteTransverseSelfPairsTarget_holds','originalRawConsumerTarget_holds','original_map_actual_self_pair_geometry'],'verification':'FINAL_VERIFICATION.json','report':'REPORT.md','attribution':{'initial_target_scaffold':'stopped C2 Codex CLI','LocalSelfPairGeometry':'Codex bottom_carrier_cover','TransverseSelfPairGeometry_final_consumers_audit':'Codex bottom_pball_endpoint','reused_linear_pairing':'DeepSeek DS089','reused_coordinate_and_IFT':'Codex C3','reused_relative_immersion':'Codex C2'},'next_consumer':'Original actual immersed sheet self-intersection bookkeeping; finite indexing conditional on genuine native self-transversality','limitations':record['honest_remaining']}
(R/'HANDOFF.json').write_text(json.dumps(hand,indent=2)+'\n')
files=[]
for p in sorted(R.rglob('*')):
    if not p.is_file() or p.is_symlink() or 'objects' in p.relative_to(R).parts or p.name=='READY_FOR_COMMIT.json': continue
    files.append({'path':str(p.relative_to(R)),'sha256':sha(p),'bytes':p.stat().st_size})
manifest={'task':record['task'],'at':now,'status':'READY_FOR_GUARDED_HOST_COMMIT','scope':str(R),'verification':'FINAL_VERIFICATION.json','file_count':len(files),'files':files,'objects_excluded_but_hashes_recorded_in_source_bound_receipts':True,'all_failed_attempts_and_source_snapshots_preserved':True}
(R/'READY_FOR_COMMIT.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':record['status'],'count':count,'files':len(files),'warnings':sum(a['warning_count'] for a in checks)},indent=2))
