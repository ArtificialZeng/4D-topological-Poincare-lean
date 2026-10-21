#!/usr/bin/env python3
"""Record source/receipt/environment bindings after the compiler gate succeeds."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
verify=json.loads((root/'build/verification.json').read_text());assert verify['status']=='PASS'
core=json.loads((root/'environment/core_environment.json').read_text())
sources=sorted((root/'source').glob('*.lean'));owned={s.stem for s in sources}
imports={s.stem:re.findall(r'^import\s+(\S+)',s.read_text(),re.M) for s in sources}
suppliers=[]
for name in sorted(set(sum(imports.values(),[]))-owned):
    path=next((pathlib.Path(d)/(name.replace('.','/')+'.olean') for d in core['LEAN_PATH'].split(':') if (pathlib.Path(d)/(name.replace('.','/')+'.olean')).is_file()),None)
    assert path,name
    item={'module':name,'read_only_olean':str(path),'olean_sha256':sha(path)}
    source=path.parent.parent/'source'/(name+'.lean')
    if source.is_file():
        item.update({'read_only_source':str(source),'source_sha256':sha(source)})
        matches=[]
        for receipt in (source.parent.parent/'build').glob(name+'-*.json'):
            data=json.loads(receipt.read_text())
            if data.get('exit_code')==0 and data.get('source_sha256')==sha(source) and data.get('olean_sha256')==sha(path):
                matches.append(receipt)
        item['matching_compiler_receipts']=[{'path':str(p),'sha256':sha(p)} for p in sorted(matches)]
    suppliers.append(item)
reference=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Flow/CancelFlowExit.lean')
task=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/LEAD-006-codex1-crossing-region/TASK.md')
result={'task':'LEAD-006','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':str(root),'status':'BOTH_EXACT_RAW_CORE_TARGETS_COMPILED_AND_ALL_OWNED_GATE_PASSED; SOLE_DS203_PROP_EXPLICIT','raw_target_source':str(root/'source/NativeCrossingRegionTarget.lean'),'raw_target_sha256':verify['target_sha256'],'raw_target_receipt':verify['current_successful_receipts']['NativeCrossingRegionTarget'],'reference':{'read_only_path':str(reference),'sha256':sha(reference),'scope_lines':'28–1000'},'task_source':{'read_only_path':str(task),'sha256':sha(task)},'proof_route':'Actual compact invariant constant-Lyapunov limit set, original height minimum, actual p/q/middle field-rate contradictions; then actual local first-hit barrier. Exceptional leaves are corollaries of finite exit.','temporary_core_hypothesis':'Poincare4D.NativeRelativeCriticalSwap.NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget (exact frozen DS-203 Prop)','unconditional_final_consumed':False,'commit_sha':None,'git_policy':'No Git commands; leader commits. No dispatch, integration writes, other-scope writes or pushes.','official_compiler':{'path':core['lean'],'sha256':sha(pathlib.Path(core['lean']))},'environments':[{ 'path':str(p),'sha256':sha(p)} for p in [root/'environment/environment.json',root/'environment/core_environment.json']],'build_wrapper':{'path':str(root/'environment/build.py'),'sha256':sha(root/'environment/build.py')},'imports':imports,'read_only_direct_suppliers':suppliers,'verification':{'path':str(root/'build/verification.json'),'sha256':sha(root/'build/verification.json')},'owned_receipts':verify['current_successful_receipts'],'audit_counts':{k:verify[k] for k in ['owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count']},'failed_attempts':'Preserved with original snapshots/logs/JSON receipts; no failed log was removed or recast as success.','remaining_gap':verify['remaining_gap'],'excluded_claims':['reaches_bottom','reaches_top','whole cancellation','Poincare theorem']}
(root/'PROVENANCE.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
freeze=json.loads((root/'TARGET_FREEZE.json').read_text())
freeze.update({'status':result['status'],'hit_core_receipt':verify['current_successful_receipts']['NativeCrossingRegionHitCore']['receipt'],'all_owned_gate_receipt':verify['current_successful_receipts']['AuditCrossingRegion']['receipt'],'receipt_integrity_verification':str(root/'build/verification.json'),'unconditional_final_consumed':False})
(root/'TARGET_FREEZE.json').write_text(json.dumps(freeze,indent=2)+'\n')
print('PROVENANCE.json and TARGET_FREEZE.json metadata recorded; raw Target unchanged.')
