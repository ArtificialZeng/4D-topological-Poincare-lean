#!/usr/bin/env python3
"""Record actual full original germs, complete passage, and honest next DAG."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
refs=lambda p:{'path':str(p),'sha256':sha(p)}
write=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=json.loads((root/'build/verification.json').read_text());assert v['status']=='PASS'
r=v['current_successful_receipts'];task='CX-CODEX1-ACTUAL-PROTECTED-CONNECTOR-GERMS'
status=f"TRUE_RAW_BOTH_ORIGINAL_OPEN_GERMS_COMPLETE_PASSAGE_PROVED; ALL{v['owned_declaration_count']}_STD3_SAFETY_PASS"
freeze=json.loads((root/'TARGET_FREEZE.json').read_text());assert freeze['source_sha256']==sha(root/'source/ProtectedConnectorTarget.lean')
freeze.setdefault('original_pre_proof_freeze_status',freeze['status'])
freeze.update(status=status,remaining_gap_for_frozen_targets=None,temporary_core_hypotheses=[],current_successful_receipts=r,all_owned_gate_receipt=r['AuditProtectedConnector']['receipt'])
write(root/'TARGET_FREEZE.json',freeze)
for n in ['00','01','02']:
 p=root/f'CHECKPOINT{n}.json';d=json.loads(p.read_text());d.setdefault('original_author_checkpoint_status',d['status']);d.update(final_status=status,all_owned_gate_receipt=r['AuditProtectedConnector']['receipt'],expanded_consumer_receipt=r['ProtectedConnectorConsumers']['receipt'],remaining_gap_for_checkpoint=None);write(p,d)
write(root/'CHECKPOINT03.json',{'status':status,'claims':['expanded literal original-input consumer','all-owned private/generated transitive std3 and safety'],'current_successful_receipts':r,'verification':refs(root/'build/verification.json'),'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'commit_sha':None})
theorems={
 'raw_field':'Poincare4D.ProtectedConnectorField.actualProtectedConnectorFieldTarget_holds',
 'complete_flow':'Poincare4D.ProtectedConnectorFlow.exists_complete_protected_flow',
 'closed_passage':'Poincare4D.ProtectedConnectorMain.passage_of_field',
 'raw_full':'Poincare4D.ProtectedConnectorMain.actualProtectedConnectorTarget_holds',
 'exact_field_consumer':'Poincare4D.ProtectedConnectorConsumers.exact_raw_field_target',
 'exact_full_consumer':'Poincare4D.ProtectedConnectorConsumers.exact_raw_protected_connector_target',
 'expanded_original_consumer':'Poincare4D.ProtectedConnectorConsumers.expanded_original_protected_connector_consumer'}
gap={'status':'OPEN','not_a_raw_final_input':True,
 'first_missing_consumer':'Produce and mark the actual original-g monotone connector and its velocity compatibility with the selected ORIGINAL model fields/collars for the actual global goodpair. Retain the required full original model BALLS and supply the protected family/basin data required by cancellation.',
 'why_not_closed':'This theorem consumes honest original fields, their disjoint regular placement and actual along-curve compatibility. It produces literal full OPEN endpoint germs, but does not produce that placement/compatibility for the selected global pair, preserve entire prescribed model balls, or infer a full basin/family from one orbit.'}
outside=['produce/mark actual monotone curve and old-model compatibility for the selected global goodpair','full original model BALL retention and protected family/basin/cancellation interface','long proper scheduling/global relative low-high cancellation and normalization','Whitney framing/DET/M3','SAME-W global proper product and original topological Poincare theorem']
rows='\n'.join(f"| {m} | build/{pathlib.Path(d['receipt']).name} | 0 |"for m,d in r.items())
failrows='\n'.join(f"- build/{pathlib.Path(p).name}"for p in v['failure_receipts'])
report=f'''# Actual protected connector retains both original germs — proved

{status}. Both frozen raw targets are proved. No temporary Core success input or proof gap remains for this packet. No full Poincare theorem is claimed. Root contract5544ae7aee3242da8bf668d1ea914f177bd25c74 and predecessor hostb6d3bc72107fe4410aff736342ba5a3ca841a302 are user-reported. No Git command was used; coordinator commit is pending.

## Exact honest inputs and outputs

SAME OriginalMorseData D₀ and SAME actual W=CappedCylinder U carry original g. Inputs include actual MonotoneArc gamma across a positive endpoint margin, an open interior/noncritical O, two ORIGINAL globally smooth native fields X0/X1, disjoint open U0/U1⊆O, positive eta with 2eta<b-a, and actual compact endpoint subarcs K0=gamma''Icc a(a+eta)⊆U0 and K1=gamma''Icc(b-eta)b⊆U1. Literal dg(Xi)<0 holds on Ui. Whenever a central gamma(t) lies in Ui, Xi(gamma(t)) is exactly -mfderiv(gamma)(t)(1). No assembled field, successful flow/orbit, desired germ certificate, global Boundaryless W or wide-band end regularity is a raw premise. Target002 compiled and was frozen BEFORE any owned proof source was created; its bytes are unchanged.

The producer supplies a globally native-smooth compact field Y supported inside O; OPEN N containing the ENTIRE actual central arc with strict negative derivative in native AND five models; OPEN E0/E1 containing K0/K1 and contained U0/U1; and Y=Xi on EVERY point of Ei. These are full open ORIGINAL field germs, with their original off-curve speeds retained. Along the entire central interval Y(gamma(t))=-gamma'(t). No normalization of Xi or unit-rate claim off the curve occurs.

It internally constructs the actual globally complete jointly smooth native/five flow Psi of Y on SAME W. Y vanishes and Psi is fixed for ALL real times on a whole OPEN neighbourhood of BOTH physical ends. For EVERY s,t∈Icc a b, Psi(s-t)(gamma(s))=gamma(t), hence in particular every requested a≤t≤s≤b descending passage. For EVERY r∈uIcc 0(s-t), s-r∈Icc a b, Psi r(gamma(s))=gamma(s-r), and the ORIGINAL height is exactly s-r. Every s∈Ioc a b has positive finite first-hit time s-a, endpoint gamma(a), whole prior closed trajectory inside the actual compact curve trace, and all earlier Ico heights strictly greater than a. Endpoints and whole intervals are proved, not only a pointwise existence statement.

## Real construction checkpoints

CP1 reuses the prior actual positive prescribed connector field A and sets Y0=-A.V. Its genuine open unit room contains the compact arc and dg(Y0)=-1 there. For each compact endpoint subarc, an actual compact buffer Bi lies inside Ui∩A.N. Smooth compact cutoff pi is one on Bi, hence on the OPEN buffer Ei=interior Bi containing Ki, and supported inside Ui∩A.N. Disjoint Ui gives literal vanishing of the opposite cutoff on Ui, so the two cutoffs cannot be active together. The actual formula is

```text
Y(x) = p0(x)·X0(x) + p1(x)·X1(x) + (1-p0(x)-p1(x))·Y0(x).
```

All sections are globally smooth. Its support lies in the compact union of the two cutoff supports and the old baseline support, a subset of O. The strict convex-rate argument covers weights0 and1: the baseline and every active original field have strictly negative derivative. Every active summand agrees with the negative gamma velocity along the curve, and the weights sum exactly1. On E0, p0=1 and p1=0, so Y=X0 literally; likewise Y=X1 on E1. Interiority of O separates the compact support union from BOTH physical ends, producing a true open end-zero room. Both-model rate transport uses the existing exact native/five supplier.

CP2 constructs a genuine COMPLETE smooth flow from native compact-support completeness, tangency and uniqueness. A new descending ProtectedField structure is used: the old InteriorField unit-rate output is only a baseline supplier and is NOT falsely imposed on the assembled field. To prove the closed passage, choose c=(a+b)/2. On the OPEN interval (a,b), gamma is an integral curve of -Y and r↦Psi(c-r)(gamma c) is a genuine time reversal of the complete Y flow. Existing boundary-valid native uniqueness identifies them there. Actual continuity extends their equality to closure(Ioo a b)=Icc a b. The flow group law then changes the starting point from gamma(c) to ANY gamma(s), including endpoints. Thus no compatibility of Xi with gamma outside the stated closed central interval is fabricated. Whole intermediate equations, old-g clock and first hitting follow from the actual orbit identity.

CP3 exact raw field and full-flow targets plus the expanded original-input consumer compile. The expanded consumer spells out the actual open smooth-curve neighbourhood, original fields, disjoint open placements, compact endpoint subarcs, strict rates and along-curve compatibility, then exposes literal field/flow functions, both full open germs, support, both-model dynamics, open whole-end stationarity and every closed-segment/first-hit equation.

## Official435 and all-owned verification

| Module | Current source-bound receipt | Exit |
|---|---|---|
{rows}

Compiler: {v['official_compiler']['version_output']}. All {v['owned_declaration_count']} owned declarations across {v['owned_module_count']} modules pass std3/safety, including {v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated declarations (overlapping subsets). The gate enumerates constants by owning module with exporting disabled, checks EVERY transitive axiom dependency against propext/Classical.choice/Quot.sound, rejects owned axioms, unsafe/partial declarations and implementedBy overrides, requires nonempty coverage of every owned module, and verifies both exact raw targets and the expanded original consumer.

build/verification.json checks all {v['compiler_attempts_checked']} compiler attempts, source snapshot/log/environment hashes, current source/object bindings, frozen-target-before-proof chronology, audit counts and selected read-only supplier bindings. Every actual build enforces official435, autoImplicit=false, finite heartbeats and 240-second timeout. All {len(v['failure_receipts'])} failed attempts and their original source snapshots/logs are preserved:

{failrows}

Target001 needed an explicit real comparison rather than inference from the real tangent alias; Field001 needed typed real rate functions in the convex-rate expression; Main001–003 caught beta-reduction/model inference and time-reversal elaboration issues plus an already-solved closure goal. Main004 uses explicitly typed intermediate integral-curve statements and exits0. Current sources have no proof hole or sorryAx; provisional error-recovery prints remain only in the archived failed logs. Harmless unused-variable/section/tactic/style lints remain.

Named source/object hashes and available actual source-matching successful supplier receipts are recorded in environment/supplier_bindings.json and verified. The prior MonotoneConnector Target/Arc/Local/Field/Normalize/Main suppliers have actual current source+selected-object receipts. Inherited missing historical source+selected-object receipts remain explicit binding limits, including the previously recorded CappedNativeCompleteness, NativeConstrainedFieldGluing and NativeFlowUniqueness objects; no source rebuild, historical hash invention or whole-library census was performed. All imported axiom consequences actually used by the owned proofs pass the new transitive audit. This is not a full dependency-source rebuild.

## Honest next consumer and remaining DAG

The first remaining consumer must PRODUCE AND MARK the actual original-g monotone connector and its old-model velocity compatibility for the selected global goodpair. This packet consumes those honest local data. It does not establish that their disjoint placement and compatibility already exist for the global pair. It retains full open endpoint germs on Ei; retaining the entire prescribed ORIGINAL model BALLS is a separate larger requirement. A single protected orbit also does not automatically supply a protected family, basin or goodpair selection.

Remaining DAG: produce/mark the actual monotone curve and original model compatibility for the selected pair → full model BALL retention and protected family/basin/cancellation interface → global relative cancellation/normalization and long proper scheduling → Whitney framing/DET/M3/marked middle geometry → SAME-W global proper product → original topological Poincare. The actual local full-germ retention, complete provided-arc passage and first-hit leaf in this contract are closed.

## Handoff

TARGET_FREEZE.json, CHECKPOINT00–03.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json record the actual checkpoints. build/PACKET_CHECK.json verifies final hashes and scope coverage and is a metadata receipt, not a Lean compiler receipt. New writes are confined to actual_protected_connector_germs. All sealed predecessors and failures remain intact. No Git, new models, foreign/integration writes, push, account/API/billing/security changes occurred. Coordinator commits after this handoff; no new commit SHA is claimed.
'''
(root/'REPORT.md').write_text(report)
prior=root.parent/'actual_monotone_connector'
base=root.parent/'interior_corridor_unit_flow'
taskpath=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks')/task/'TASK.md'
APIs=[taskpath,prior/'source/MonotoneConnectorTarget.lean',prior/'source/MonotoneConnectorNormalize.lean',base/'source/InteriorCorridorFlow.lean',base/'source/InteriorCorridorField.lean',root.parent/'native_local_rate_normalization/source/NativeLocalRateCutoff.lean',worktree/'research/terminal_codex_wave_20261018/proper_joint_handles/resume-004/NativeFlowUniqueness.lean']
bindings=json.loads((root/'environment/supplier_bindings.json').read_text())
p={'task':task,'scope':str(root),'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'root_contract_user_reported':'5544ae7aee3242da8bf668d1ea914f177bd25c74','prior_host_commit_user_reported':'b6d3bc72107fe4410aff736342ba5a3ca841a302','theorems':theorems,
 'target_freeze':refs(root/'TARGET_FREEZE.json'),'checkpoints':[refs(root/f'CHECKPOINT{n}.json')for n in ['00','01','02','03']],
 'raw_inputs':freeze['raw_inputs'],'excluded_raw_inputs':freeze['excluded_raw_inputs'],
 'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'remaining_application_gap':gap,'outside_scope':outside,
 'named_original_apis':[refs(p)for p in APIs],'owned_sources':[refs(p)for p in sorted((root/'source').glob('*.lean'))],
 'imports':{p.stem:re.findall(r'^import\s+(\S+)',p.read_text(),re.M)for p in sorted((root/'source').glob('*.lean'))},
 'owned_receipts':r,'official_compiler':v['official_compiler'],'environment':refs(root/'environment/environment.json'),'build_wrapper':refs(root/'environment/build.py'),
 'build_bounds':{'timeout_seconds':240,'autoImplicit':False,'finite_heartbeats':True},'verification':refs(root/'build/verification.json'),
 'audit_counts':{k:v[k]for k in ['owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count','module_counts']},
 'compiler_attempts_checked':v['compiler_attempts_checked'],'failed_compiler_receipts':[refs(pathlib.Path(p))for p in v['failure_receipts']],
 'supplier_binding_verification':v['supplier_binding_verification'],'legacy_binding_note':bindings['schema_note'],
 'report':refs(root/'REPORT.md'),'commit_sha':None,'commit_policy':'No Git; coordinator commits; authorized actual consecutive checkpoints completed without ordinary review wait.','no_models_or_push_or_foreign_writes':True}
write(root/'PROVENANCE.json',p)
h={k:p[k]for k in ['task','scope','status','theorems','target_freeze','checkpoints','raw_inputs','excluded_raw_inputs','remaining_gap_for_frozen_targets','temporary_core_hypotheses','remaining_application_gap','outside_scope','owned_receipts','verification','audit_counts','report','commit_sha','commit_policy']};h.update(provenance=refs(root/'PROVENANCE.json'),final_manifest=str(root/'ARTIFACTS.json'));write(root/'HANDOFF_FINAL.json',h)
excluded={root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'}
files=sorted(p for p in root.rglob('*')if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts)
m={'task':task,'scope':str(root),'status':status,'commit_sha':None,'no_git_used':True,
 'commit_paths':sorted(str(p.relative_to(worktree))for p in set(files)|excluded),
 'files':[{'path':str(p.relative_to(worktree)),'sha256':sha(p)}for p in files],
 'unhashed_self_and_generated_check_paths':sorted(str(p.relative_to(worktree))for p in excluded),
 'objects_not_requested_for_commit':[refs(p)for p in sorted((root/'objects').glob('*.olean'))],
 'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'remaining_application_gap':gap,'outside_scope':outside};write(root/'ARTIFACTS.json',m)
print(status)
