#!/usr/bin/env python3
"""Bind the proved raw reversal to actual compiler, reference and gate evidence."""
import datetime,difflib,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
v=json.loads((root/'build/verification.json').read_text())
assert v['status']=='PASS'
config=json.loads((root/'environment/environment.json').read_text())
base=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435')
dg=base/'differential-geometry/DifferentialGeometry/Topology/Morse'
mathlib=base/'formal/.lake/packages/mathlib'
worktree=root.parents[2]
native=worktree/'research/git_codex/native_relative_critical_swap'
task=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CX-CODEX1-NATIVE-NEGATIVE-DUAL/TASK.md')
reference=dg/'Rearrangement/NegDual.lean'
port=root/'source/NativeNegativeDualReference.lean'
patch=root/'environment/reference_namespace.patch'
patch.write_text(''.join(difflib.unified_diff(reference.read_text().splitlines(True),port.read_text().splitlines(True),fromfile=str(reference),tofile=str(port))))
# Verify the namespace port by exact, specified textual substitutions.
expected=reference.read_text().replace('namespace DifferentialGeometry.Topology\n', '''/-! Namespace-only port of pinned reference NegDual.lean. Its original
source is read-only; no original index/sign fact is rediscovered here. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.NativeNegativeDualReference
open DifferentialGeometry.Topology
''',1)
expected=expected.replace('  have h := hf.neg\n','  have h := Poincare4D.NativeNegativeDualReference.MorseStrip.neg hf\n')
expected=expected.replace("  have h' := h.neg hf.neg\n", "  have h' := Poincare4D.NativeNegativeDualReference.isSelfIndexing.neg\n    (Poincare4D.NativeNegativeDualReference.MorseStrip.neg hf) h\n")
expected=expected.replace("  have h' := h.neg\n", "  have h' := Poincare4D.NativeNegativeDualReference.ModifiedWithin.neg h\n")
expected=expected.replace('end DifferentialGeometry.Topology\n','end Poincare4D.NativeNegativeDualReference\n')
assert expected==port.read_text(),'Unexpected change in reference namespace port'

sources=sorted((root/'source').glob('*.lean'))
owned={s.stem for s in sources}
imports={s.stem:re.findall(r'^import\s+(\S+)',s.read_text(),re.M) for s in sources}
external=set(sum(imports.values(),[]))-owned
banks=[pathlib.Path(d) for d in config['LEAN_PATH'].split(':')]
banks.append(pathlib.Path(config['lean']).parent.parent/'lib/lean')
suppliers=[]
for name in sorted(external):
    relative=pathlib.Path(name.replace('.','/'))
    obj=next((d/relative.with_suffix('.olean') for d in banks if (d/relative.with_suffix('.olean')).is_file()),None)
    assert obj,'Missing actual imported object: '+name
    item={'module':name,'read_only_olean':str(obj),'olean_sha256':sha(obj)}
    candidates=[obj.parent.parent/'source'/(name+'.lean'),obj.parent.parent/(name+'.lean'),mathlib/relative.with_suffix('.lean'),base/'differential-geometry'/relative.with_suffix('.lean')]
    source=next((p for p in candidates if p.is_file()),None)
    if source:
        item.update({'read_only_source':str(source),'source_sha256':sha(source)})
        matches=[]
        for path in (source.parent.parent/'build').glob(name+'-*.json'):
            r=json.loads(path.read_text())
            if r.get('exit_code')==0 and r.get('source_sha256')==sha(source) and r.get('olean_sha256')==sha(obj):
                matches.append({'path':str(path),'sha256':sha(path)})
        item['matching_prior_compiler_receipts']=matches
    suppliers.append(item)

# These exact read-only APIs delimit both the proof and the honest next condition.
originals=[(reference,'Pinned NegDual reference reused by namespace port'),
(dg/'Strip/Foundations/GradientLike.lean','MorseNormalChart:76 and GradientLikeStrip:559; actual fields/radius inequalities'),
(dg/'Strip/Foundations/ModelField.lean','Actual modelField:196 and normal form derivative'),
(mathlib/'Mathlib/Geometry/Manifold/IntegralCurve/Transform.lean','IsMIntegralCurve.comp_mul:145 with scalar -1, for both models'),
(native/'NativeRelativeGradientFlow.lean','Actual ten-field RelativeGradientFlow:27'),
(native/'NativeRelativeGradientStrip.lean','Native original strip API, read-only'),
(native/'NativeNormalCharts.lean','Native original normal chart API, read-only'),
(native/'NativeFieldModelTransport.lean','Actual toNativeField:31 on the same W'),
(worktree/'research/git_codex/native_relative_cancel_modification/source/NativeRelativeCancelModificationTarget.lean','Previously closed R exact consumer; read-only only to state remaining high-pair input'),
(worktree/'research/git_codex/native_good_cancel_consts/source/NativeGoodCancelConstsTarget.lean','Exact nativeGoodPairAt/NativeGood geometric packet; no existence claimed here'),
(task,'Exact current human-assigned task, integration read-only')]
for p,_ in originals:assert p.is_file(),p

result={
 'task':'CX-CODEX1-NATIVE-NEGATIVE-DUAL',
 'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'scope':str(root),
 'status':'EXACT_RAW_NATIVE_NEGATIVE_DUAL_PROVED; BOTH_CHECKPOINTS_COMPLETE; ALL_OWNED_STD3_SAFETY_PASS',
 'theorem':'Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualFinal.nativeNegativeDualTarget_holds',
 'first_checkpoint_theorem':'Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualChartCheckpoint.nativeNegativeDualChartTarget_holds',
 'target_source':str(root/'source/NativeNegativeDualTarget.lean'),
 'target_sha256':v['target_sha256'],
 'temporary_core_hypotheses':[],
 'extra_raw_original_criticality_inputs':[],
 'remaining_gap_for_frozen_target':None,
 'proof_route':'Explicit involutive coordinate CLE, norm/normal-form/model-field conjugacies; original criticality derived from actual normal charts and nondegeneracy from original MorseStrip; actual -V gradient strip; actual time-reversed ten-field native/five flow. Same W, same crit, exact old R/Rprime/r0/rm and literal carriers/physical ends.',
 'reference_reuse':{'source':str(reference),'source_sha256':sha(reference),'owned_port':str(port),'port_sha256':sha(port),'namespace_patch':str(patch),'patch_sha256':sha(patch),'exact_namespace_substitutions_verified':True,'reason':'Original NegDual compiled module unavailable in inherited object path; permitted owned namespace port of pinned source. No reference-library rebuild; no claimed new proof of index/sign facts.'},
 'original_apis':[{'path':str(p),'sha256':sha(p),'use':use} for p,use in originals],
 'read_only_direct_import_suppliers':suppliers,
 'imports':imports,
 'official_compiler':v['official_compiler'],
 'environment':{'path':str(root/'environment/environment.json'),'sha256':sha(root/'environment/environment.json')},
 'build_wrapper':{'path':str(root/'environment/build.py'),'sha256':sha(root/'environment/build.py'),'timeout_seconds':240,'autoImplicit':False,'finite_heartbeat_limits':True},
 'owned_receipts':v['current_successful_receipts'],
 'verification':{'path':str(root/'build/verification.json'),'sha256':sha(root/'build/verification.json'),'verifier':str(root/'environment/verify_receipts.py'),'verifier_sha256':sha(root/'environment/verify_receipts.py')},
 'audit_counts':{k:v[k] for k in ['owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count','module_counts']},
 'compiler_attempts_checked':v['compiler_attempts_checked'],
 'failed_compiler_receipts':[{'path':p,'sha256':sha(pathlib.Path(p))} for p in v['failure_receipts']],
 'user_reported_upstream_commits':{'authority_integration':'d18e97a2b','previous_completed_R_packet':'b3e44ddee'},
 'commit_sha':None,
 'actions':'All writes confined to new assigned scope. No Git, model dispatch, other-scope writes, integration edits, dependency rebuilds, account/API/billing change, or push. Coordinator commits.',
 'remaining_normalization_input':'An actual selected dual 0/1 cancellation-ready pair, including the geometric nativeGoodPairAt/canonical cone input on a suitable two-critical-point strip. Existing R consumer requires compatible epsilon/radii/height separation, CanonicalBufferCone, NativeFullCancelConsts, NativeGood, and integral flow of the assembled cancellation field. None is inferred from index reversal.',
 'scope_limits':['No high-pair selection or full 0/5 removal.','No normalization N, Whitney/DET, proper product, or full Poincare completion claimed.'],
 'report':{'path':str(root/'REPORT.md'),'sha256':sha(root/'REPORT.md')}
}
(root/'PROVENANCE.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
freeze=json.loads((root/'TARGET_FREEZE.json').read_text())
assert freeze['source_sha256']==v['target_sha256']
freeze.update({'status':result['status'],'chart_checkpoint_receipt':v['current_successful_receipts']['NativeNegativeDualChartCheckpoint']['receipt'],'main_receipt':v['current_successful_receipts']['NativeNegativeDualFinal']['receipt'],'expanded_consumer_receipt':v['current_successful_receipts']['NativeNegativeDualConsumers']['receipt'],'all_owned_gate_receipt':v['current_successful_receipts']['AuditNegativeDual']['receipt'],'verification':str(root/'build/verification.json'),'temporary_core_hypotheses':[],'remaining_gap_for_frozen_target':None})
(root/'TARGET_FREEZE.json').write_text(json.dumps(freeze,indent=2)+'\n')
handoff={'task':result['task'],'status':result['status'],'theorem':result['theorem'],'first_checkpoint_theorem':result['first_checkpoint_theorem'],'target_freeze':str(root/'TARGET_FREEZE.json'),'chart_checkpoint_receipt':freeze['chart_checkpoint_receipt'],'full_reversal_receipt':freeze['main_receipt'],'raw_expanded_and_given_pair_consumer_receipt':freeze['expanded_consumer_receipt'],'all_owned_gate_receipt':freeze['all_owned_gate_receipt'],'verification':result['verification'],'audit_counts':result['audit_counts'],'remaining_gap_for_frozen_target':None,'remaining_normalization_input':result['remaining_normalization_input'],'temporary_core_hypotheses':[],'commit_sha':None,'commit_policy':'No Git; coordinator commits. No ordinary review wait was taken.','report':result['report'],'provenance':{'path':str(root/'PROVENANCE.json'),'sha256':sha(root/'PROVENANCE.json')},'source_receipts':result['owned_receipts']}
(root/'HANDOFF_FINAL.json').write_text(json.dumps(handoff,indent=2,ensure_ascii=False)+'\n')
print('PROVENANCE, TARGET_FREEZE metadata and HANDOFF_FINAL recorded; frozen raw source unchanged; exact reference namespace substitutions verified.')
