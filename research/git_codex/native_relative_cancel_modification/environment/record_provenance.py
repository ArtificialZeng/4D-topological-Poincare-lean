#!/usr/bin/env python3
"""Record actual source/compiler/receipt bindings after the owned gate passes."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
verify=json.loads((root/'build/verification.json').read_text());assert verify['status']=='PASS'
config=json.loads((root/'environment/environment.json').read_text())
sources=sorted((root/'source').glob('*.lean'));owned={s.stem for s in sources}
imports={s.stem:re.findall(r'^import\s+(\S+)',s.read_text(),re.M) for s in sources}
external=set(sum(imports.values(),[]))-owned
external.add('NativeCancelPhysicalEnds')
suppliers=[]
for name in sorted(external):
    obj=next((pathlib.Path(d)/(name.replace('.','/')+'.olean') for d in config['LEAN_PATH'].split(':') if (pathlib.Path(d)/(name.replace('.','/')+'.olean')).is_file()),None)
    assert obj,name
    item={'module':name,'read_only_olean':str(obj),'olean_sha256':sha(obj)}
    source=obj.parent.parent/'source'/(name+'.lean')
    if source.is_file():
        item.update({'read_only_source':str(source),'source_sha256':sha(source)})
        matches=[]
        for p in (source.parent.parent/'build').glob(name+'-*.json'):
            d=json.loads(p.read_text())
            if d.get('exit_code')==0 and d.get('source_sha256')==sha(source) and d.get('olean_sha256')==sha(obj):
                matches.append({'path':str(p),'sha256':sha(p)})
        item['matching_compiler_receipts']=matches
        if name in {'NativeBottomFinal','NativeCancelPhysicalEnds','NativeCancelEndHeights'}:
            assert matches,'Required actual producer receipt mismatch: '+name
    suppliers.append(item)
original=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/CancelFunction.lean')
physical=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_field_assembly/source/NativeCancelFieldAssembly.lean')
middle=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_middle_field/source/NativeMiddleField.lean')
task=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CX-CODEX1-RELATIVE-CANCEL-ENDS/TASK.md')
result={'task':'CX-CODEX1-RELATIVE-CANCEL-ENDS','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':str(root),'status':'UNCONDITIONAL_EXACT_RAW_R_PROVED; ALL_OWNED_STD3_SAFETY_AND_EXPANDED_CONSUMERS_PASS','theorem':'Poincare4D.NativeRelativeCriticalSwap.NativeRelativeCancelModification.nativeRelativeCancelModificationTarget_holds','target_source':str(root/'source/NativeRelativeCancelModificationTarget.lean'),'target_sha256':verify['target_sha256'],'temporary_core_hypotheses':[],'remaining_gap_for_frozen_target':None,'proof_route':'Use original SAME-Phi transit and compiled original bottom/top; postcompose its constructed modification with the smooth increasing inverse of its actual unit-speed scalar profile. Compiled physical-end flow/height producers give literal transit times, so the calibrated function equals original g on all physical ends.','physical_end_set':'Set.range (bottom (U:Set P)) ∪ Set.range (top (U:Set P))','original_sources':[{'path':str(p),'sha256':sha(p)} for p in [original,physical,middle,task]],'read_only_direct_and_physical_end_suppliers':suppliers,'imports':imports,'official_compiler':{'path':config['lean'],'sha256':sha(pathlib.Path(config['lean']))},'environment':{'path':str(root/'environment/environment.json'),'sha256':sha(root/'environment/environment.json')},'build_wrapper':{'path':str(root/'environment/build.py'),'sha256':sha(root/'environment/build.py'),'timeout_seconds':240},'owned_receipts':verify['current_successful_receipts'],'verification':{'path':str(root/'build/verification.json'),'sha256':sha(root/'build/verification.json')},'audit_counts':{k:verify[k] for k in ['owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count']},'user_reported_upstream_commits':{'authority_integration':'d709c6a8a','original_bottom_top_modification':'411f6584d','completed_prior_LEAD006':'6d459deda'},'commit_sha':None,'actions':'All writes restricted to this new assigned scope; no Git, models, integration edits, other-scope writes, dependency rebuilds or pushes. No account/API/billing change.','failed_attempts':'All actual failure receipts/logs/source snapshots preserved. Transit001 exposed a Boundaryless precondition in an old scalar lemma; accepted Transit002 instead proves criticality equivalence directly with mfderiv_comp and inverse identities, with no Boundaryless premise on W.','scope_limits':['This closes the frozen physical-end relative cancellation R target only.','No global handle selection, Whitney/DET, proper product or full Poincare theorem is claimed.']}
(root/'PROVENANCE.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
freeze=json.loads((root/'TARGET_FREEZE.json').read_text());assert freeze['source_sha256']==verify['target_sha256']
freeze.update({'status':result['status'],'main_receipt':verify['current_successful_receipts']['NativeRelativeCancelModification']['receipt'],'expanded_consumer_receipt':verify['current_successful_receipts']['NativeRelativeCancelConsumers']['receipt'],'all_owned_gate_receipt':verify['current_successful_receipts']['AuditRelativeCancel']['receipt'],'verification':str(root/'build/verification.json'),'temporary_core_hypotheses':[],'remaining_gap_for_frozen_target':None})
(root/'TARGET_FREEZE.json').write_text(json.dumps(freeze,indent=2)+'\n')
print('PROVENANCE and freeze metadata recorded; raw Target unchanged; no temporary premise.')
