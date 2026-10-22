#!/usr/bin/env python3
"""Seal four actual corner germs and correctly transported native derivatives."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ref=lambda p:{'path':str(p),'sha256':sha(p)}
read=lambda p:json.loads(p.read_text())
write=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=read(root/'build/verification.json');assert v['status']=='PASS'
r=v['current_successful_receipts'];audit=r['AuditCornerGerms']['receipt']
task='CX-CODEX1-ACTUAL-CORNER-COLLAR-GERMS'
status=f"TRUE_ALL_FOUR_SAME_COLLAR_FULL_SOURCE_CORNER_GERMS_AND_NATIVE_DERIVATIVE_TRANSFER_PROVED; ALL{v['owned_declaration_count']}_STD3_SAFETY_PASS"
freeze=read(root/'TARGET_FREEZE.json');freeze.setdefault('original_pre_proof_freeze_status',freeze['status'])
freeze.update(status=status,remaining_gap_for_frozen_targets=None,temporary_core_hypotheses=[],all_owned_gate_receipt=audit)
write(root/'TARGET_FREEZE.json',freeze)
checkpoint_names=['00','00_SOURCE_POINTS','01','02']
for n in checkpoint_names:
 p=root/f'CHECKPOINT{n}.json';d=read(p);d.setdefault('original_author_checkpoint_status',d['status'])
 d.update(final_status=status,all_owned_gate_receipt=audit,remaining_gap_for_checkpoint=None);write(p,d)
write(root/'CHECKPOINT03.json',{'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'exact_raw_expanded_and_four_native_derivative_consumer_receipt':r['CornerGermConsumers'],
 'all_owned_gate_receipt':r['AuditCornerGerms'],'verification':ref(root/'build/verification.json'),
 'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'commit_sha':None})
theorems={
 'source_nonvacuity':'Poincare4D.ActualCornerCollarGerms.actual_corner_source_nonvacuity',
 'actual_axis_domain_checks':['Poincare4D.ActualCornerCollarGerms.actual_zero_source_points','Poincare4D.ActualCornerCollarGerms.actual_one_source_points'],
 'actual_join_corner_plateau':'Poincare4D.ActualCornerCollarGerms.actual_join_corner_germ',
 'four_full_source_germs':['Poincare4D.ActualCornerCollarGerms.'+n for n in ['lower_zero_germ','lower_one_germ','upper_zero_germ','upper_one_germ']],
 'raw_target':'Poincare4D.ActualCornerCollarGerms.actualCornerCollarGermsTarget_holds',
 'raw_consumer':'Poincare4D.ActualCornerCollarGerms.exact_raw_corner_target',
 'expanded_original_consumer':'Poincare4D.ActualCornerCollarGerms.expanded_original_corner_consumer',
 'native_transfer_helper':'Poincare4D.ActualCornerCollarGerms.native_derivative_of_eventualEq',
 'four_native_transfer_consumer':'Poincare4D.ActualCornerCollarGerms.four_native_derivative_consumer'}
gap={'status':'OPEN','not_a_hidden_success_input':True,
 'closed_by_this_packet':'The FOUR actual very-near-corner eventual equalities on FULL source-plane neighborhoods for the SAME E/W, plus all four native derivative comparisons with basepoint equality and explicit tangentSpaceCast.',
 'immediate_consumer_owner':'Internal codex-desk/actual_open_edge_whitney_class owns final whole-open-edge sheet-line/uppernormal quotient/frame-class assembly.',
 'not_claimed':['No endpoint t=0 or t=1 assertion from these strict open-edge hypotheses',
 'No independent desired rank/normal-line/frame input or new canonical/free-frame replacement',
 'No proof of prescribed Whitney obstruction vanishing'],
 'further_leaves':['CD whole-open-edge prescribed normal class assembly',
 'Prescribed/global framing, embedded Whitney disk and normal thickening/injectivity',
 'Whitney/DET, actual cancellation/basins/proper scheduling',
 'SAME-W proper product and original topological Poincare theorem']}
rows='\n'.join(f"| {m} | [build/{pathlib.Path(d['receipt']).name}](build/{pathlib.Path(d['receipt']).name}) | 0 |" for m,d in r.items())
failed='\n'.join(f"- [build/{pathlib.Path(p).name}](build/{pathlib.Path(p).name})" for p in v['failure_receipts']) or 'None.'
metafailed='\n'.join(f"- [build/{pathlib.Path(p).name}](build/{pathlib.Path(p).name})" for p in v['metadata_failure_receipts']) or 'None.'
report=f'''# Actual four corner germs of the same rich whole collar — proved

{status}. The exact frozen raw target is proved, with no proof gap or temporary Core success hypothesis. The current root contract is the user-specified HEAD task, bound to the actual TASK.md hash without Git. Prior relative_smooth_nonzero_normal_section host commit 8ca07781e0abb4020f3403e2066dd69445e2872f is user-reported; no current host commit is claimed. Full Whitney framing, DET and the original theorem remain separate.

## Immediate exact interface

Import CornerGermMain or CornerGermConsumers. Namespace Poincare4D.ActualCornerCollarGerms. The direct helpers are lower_zero_germ W t ht hs, lower_one_germ W t ht hs, upper_zero_germ W t ht hs, upper_one_germ W t ht hs. They take precisely the existing rich OpenTwoMatchedEdges E and OpenWholeCollar W on the SAME original TubeArcData A, O/T/Q/S/a/b and original gammaL/gammaR. No new desired germ, neighborhood/domain witness, successful regularity or line/frame condition is a raw input.

For eta=E.edges.F.width and default d=A.arcs.leftExtension(0), they prove eventual equality at the original source Plane point (0,t) of W.collar.map composed with lowerRibbonSource or upperRibbonSource to the EXACT corresponding joinExtension of E.edges.F.zeroLower, oneLower, zeroUpper or oneUpper. Zero-corner hypotheses are 0<t<eta/8; one-corner hypotheses are 0<1-t<eta/8. The given whole map, selected corners and actual joins are unchanged. Endpoint times 0 and 1 are not claimed.

The equalities are on genuine neighborhoods in the ENTIRE TWO-DIMENSIONAL source Plane, including transverse directions. They are not merely equalities restricted to the ribbon axis or edge. The internal CD actual_open_edge_whitney_class author can consume these helpers directly for the remaining actual whole-open-edge normal-class assembly.

## Frozen target and source-point nonvacuity checkpoint

CornerGermTarget-002 compiled exit0 and its source was frozen before proof work. Target001 was a genuine namespace-ambiguity elaboration failure among the three existing Plane aliases, preserved unchanged in its receipt/log/snapshot. A local alias disambiguated the same source type; no mathematical input or conclusion changed. Frozen source bytes remain unchanged.

BEFORE the germ core was written/compiled, CornerGermPoints-001 proved the actual source-domain checks and source nonvacuity. It derives membership of lower/upperRibbonSource(0,t) in the actual zeroPatch or onePatch and of (0,t) in all four corresponding joinOpen domains from the actual positive width, width_small and strict time inequalities. The original join's axis_in, not an asserted successful domain witness, supplies its genuine domain membership. The two actual corner parameter pairs lie in openSquare(eta/16).

The explicit choices t0=eta/16 and t1=1-eta/16 satisfy both strict windows and lie in the corresponding actual zero/one join domains. CHECKPOINT00_SOURCE_POINTS.json binds this pre-core proof. The receipt verifier separately checks that every CornerGermLocal build started AFTER the successful point-check receipt. These are not empty time intervals, and no original selected join is replaced by a hypothetical substitute.

## Actual local proof, using the corner identities

The full whole-collar projections W.zero and W.one retain equality on the genuine OPEN zeroPatch/onePatch to C0.map or C1.map after the original sourceCornerHomeo inverse. The central W.lower/W.upper strips do NOT reach arbitrarily close to the vertices. They are not used by any of the four new germ proofs. C3's six retained central edge restrictions remain unchanged and separately usable.

First prove four inverse-source identities on full neighborhoods of (0,t). At a zero corner, the actual old formulas are

```text
lowerRibbonSource(sigma,t) = cornerSourceZero(t-sigma,sigma),
upperRibbonSource(sigma,t) = cornerSourceZero(sigma,t-sigma).
```

At a one corner they are the corresponding cornerSourceOne formulas with local time 1-t. The strict small-time bound puts the actual parameter pairs inside openSquare(eta/16), and continuity preserves that membership on a genuine source neighborhood. The width_small bound ensures eta/16<=1/8, where the ACTUAL global sourceCornerHomeo agrees with the original polynomial cornerSource. Continuity also keeps the old time in the true edgeScale zero plateau t<1/3 or one plateau t>2/3. The resulting homeomorphism inverse identities are exact for EVERY nearby source pair, not just at sigma=0.

Second, actual_join_corner_germ uses the SAME ActualTubeJoin J. Its actual joinOpen is open and contains the source axis point by the derived time bound -eta<cornerTime(last,t)<eta. The strict inequality cornerTime(last,t)<eta/4 persists on an open source neighborhood. On that neighborhood, unfold only the actual extended join on its actual domain and apply J.corner. This yields literal joinExtension J d = K composed with the original corner parameters. The old private plateau lemma is not treated as an imported theorem; the short argument uses the original exported domain/map/corner fields directly. No interpolation, rank gluing, new corner map or general smoothing pipeline is rebuilt.

For each case, continuity of the lower/upper source homeomorphism sends a neighborhood into the actual open zero/one patch, using the point membership already proved. Intersect that neighborhood with the inverse-source germ and actual join-corner germ. W.zero/W.one, the actual source inverse equation and J.corner then identify BOTH sides with the identical C0.map or C1.map at the identical original corner parameters. This proves all four full-source eventual equalities, preserving the true reversal at the one corner and the actual transverse signs.

## Native derivative consumers

exact_raw_corner_target consumes the frozen raw target directly. expanded_original_corner_consumer exposes all FOUR eventual equalities for the same actual E and W. four_native_derivative_consumer exposes all FOUR comparisons in the original native target atlas.

NativeDerivativeAgreement f g p retains BOTH the actual basepoint equality f(p)=g(p) and the correctly typed formula

```text
mfderiv f p = tangentSpaceCast(g(p),f(p)) composed with mfderiv g p.
```

This is Mathlib Filter.EventuallyEq.mfderiv_eq with its original native source/target models. It does not silently compare tangent fibers at different basepoints or replace them by a globally trivial E4 space. The supplied eventual equality also proves the basepoints identical. Each of the four native comparisons is proved from its corresponding actual full-source germ; no differentiability or rank success assumption is added.

## Official435 and all-owned source-bound evidence

| Module | Current source-bound receipt | Exit |
|---|---|---|
{rows}

Compiler: {v['official_compiler']['version_output']}. All builds enforce autoImplicit=false, finite heartbeats and a 240-second subprocess bound, including the audit. The actual all-owned AuditCornerGerms checks EVERY {v['owned_declaration_count']} declaration across all {v['owned_module_count']} owned modules, including {v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated declarations (overlap), with nonempty coverage in every module. Transitive axioms are restricted to propext/Classical.choice/Quot.sound; owned axioms, unsafe/partial declarations and implementedBy overrides are rejected. Both the exact/expanded consumers, the nonvacuity source-point theorem and all four native derivative transfers are included in actual owned-module coverage.

[build/verification.json](build/verification.json) verifies all {v['compiler_attempts_checked']} compiler attempts, exact source snapshots/log/environment hashes, current source/object bindings, frozen-before-proof chronology, pre-core source-point chronology, actual audit counts and exact consumer names. It verifies {v['supplier_binding_verification']['supplier_count']} named original source/object bindings; {v['supplier_binding_verification']['source_receipt_bound_count']} have actual source/selected-object matching success receipts. The exact C3 CP2_INTERFACE bindings are also checked against its immutable selected objects. Missing historical hash fields, if any, are never invented; current hashes remain labeled current. This is author kernel/receipt evidence, not an independent full semantic review or whole dependency rebuild. No unchanged supplier or prior general rank/smoothing/gluing module was rebuilt, and no new namespace overlay was created.

All failed compiler attempts, snapshots and logs remain:

{failed}

Target001 exposed existing Plane-name ambiguity. Local001 exposed bool-conditional unfolding in continuity and unconstrained implicit neighborhood basepoints; the corrections use the already proved corner_time_smooth and explicitly typed ContinuousAt statements at (0,t). No premise was strengthened. Current successful declarations have no proof hole or nonstandard axiom. Any provisional error-recovery output in failed logs remains historical. Harmless unused-variable/section-variable lints remain.

Metadata failures are separately preserved and never compiler receipts:

{metafailed}

## Honest remaining DAG and handoff

The FOUR actual corner-germ helper obligation is CLOSED, including the optional correctly transported native derivative consumer. CD actual_open_edge_whitney_class remains responsible for final whole-open-edge sheet-line/uppernormal quotient/frame-class assembly using its already proved join/middle geometry and source-homeomorphism derivative-range transport. That assembly is not duplicated here or relabeled complete by these helper lemmas.

Further obligations remain: actual prescribed/global framing and the geometric Whitney boundary class/obstruction problem → smooth framed embedded Whitney disk, normal thickening and required injectivity → Whitney/DET and actual cancellation/basin/proper scheduling → SAME-W proper product → original topological Poincare theorem. There is no new canonical/free-frame substitution, zero-obstruction assumption, endpoint-time theorem, DET, cancellation or full-theorem claim.

TARGET_FREEZE.json, CHECKPOINT00.json, CHECKPOINT00_SOURCE_POINTS.json, CHECKPOINT01–03.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json seal the packet. build/PACKET_CHECK.json verifies final metadata hashes and complete exclusive-scope coverage. All writes remain inside actual_corner_collar_germs; sealed predecessor bytes and failure history remain untouched. No Git, new model, push, foreign/integration write or account/API/billing change occurred. Coordinator commit pending; commit_sha is null.
'''
(root/'REPORT.md').write_text(report)
taskpath=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks')/task/'TASK.md'
bindings=read(root/'environment/supplier_bindings.json')
p={'task':task,'scope':str(root),'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'root_contract_user_reported':'HEAD at exact task path; no Git used to resolve HEAD',
 'prior_host_commit_user_reported':'8ca07781e0abb4020f3403e2066dd69445e2872f','theorems':theorems,
 'target_freeze':ref(root/'TARGET_FREEZE.json'),'checkpoints':[ref(root/f'CHECKPOINT{n}.json') for n in checkpoint_names+['03']],
 'raw_inputs':freeze['raw_inputs'],'excluded_raw_inputs':freeze['excluded_raw_inputs'],
 'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'remaining_application_gap':gap,
 'named_original_apis':[ref(taskpath)]+[ref(pathlib.Path(s['source'])) for s in bindings['suppliers']],
 'owned_sources':[ref(p) for p in sorted((root/'source').glob('*.lean'))],
 'imports':{p.stem:re.findall(r'^import\s+(\S+)',p.read_text(),re.M) for p in sorted((root/'source').glob('*.lean'))},
 'owned_receipts':r,'official_compiler':v['official_compiler'],'environment':ref(root/'environment/environment.json'),
 'build_wrapper':ref(root/'environment/build.py'),'build_bounds':{'timeout_seconds':240,'autoImplicit':False,'finite_heartbeats':True},
 'verification':ref(root/'build/verification.json'),
 'audit_counts':{k:v[k] for k in ['owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count','module_counts']},
 'compiler_attempts_checked':v['compiler_attempts_checked'],'failed_compiler_receipts':[ref(pathlib.Path(p)) for p in v['failure_receipts']],
 'metadata_failure_receipts':[ref(pathlib.Path(p)) for p in v['metadata_failure_receipts']],
 'supplier_binding_verification':v['supplier_binding_verification'],'legacy_binding_note':bindings['schema_note'],
 'no_dependency_rebuild_or_new_overlay':True,'report':ref(root/'REPORT.md'),'commit_sha':None,
 'commit_policy':'No Git; coordinator commits; actual consecutive authorized checkpoints completed without ordinary review wait.',
 'no_models_or_push_or_foreign_writes':True}
write(root/'PROVENANCE.json',p)
h={k:p[k] for k in ['task','scope','status','theorems','target_freeze','checkpoints','raw_inputs','excluded_raw_inputs','remaining_gap_for_frozen_targets','temporary_core_hypotheses','remaining_application_gap','owned_receipts','verification','audit_counts','report','commit_sha','commit_policy']}
h.update(provenance=ref(root/'PROVENANCE.json'),final_manifest=str(root/'ARTIFACTS.json'));write(root/'HANDOFF_FINAL.json',h)
excluded={root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'}
files=sorted(p for p in root.rglob('*') if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts)
write(root/'ARTIFACTS.json',{'task':task,'scope':str(root),'status':status,'commit_sha':None,'no_git_used':True,
 'commit_paths':sorted(str(p.relative_to(worktree)) for p in set(files)|excluded),
 'files':[{'path':str(p.relative_to(worktree)),'sha256':sha(p)} for p in files],
 'unhashed_self_and_generated_check_paths':sorted(str(p.relative_to(worktree)) for p in excluded),
 'objects_not_requested_for_commit':[ref(p) for p in sorted((root/'objects').glob('*.olean'))],
 'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'remaining_application_gap':gap})
print(status)
