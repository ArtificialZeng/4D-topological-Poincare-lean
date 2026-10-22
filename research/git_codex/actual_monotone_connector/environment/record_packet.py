#!/usr/bin/env python3
"""Record the actual prescribed-velocity/complete-orbit proof and remaining DAG."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
refs=lambda p:{'path':str(p),'sha256':sha(p)}
write=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=json.loads((root/'build/verification.json').read_text());assert v['status']=='PASS'
r=v['current_successful_receipts'];task='CX-CODEX1-ACTUAL-MONOTONE-CONNECTOR'
status=f"TRUE_RAW_ACTUAL_MONOTONE_CONNECTOR_PROVED; ALL{v['owned_declaration_count']}_STD3_SAFETY_PASS"
freeze=json.loads((root/'TARGET_FREEZE.json').read_text());assert freeze['source_sha256']==sha(root/'source/MonotoneConnectorTarget.lean')
freeze.setdefault('original_pre_proof_freeze_status',freeze['status'])
freeze.update(status=status,remaining_gap_for_frozen_targets=None,temporary_core_hypotheses=[],current_successful_receipts=r,all_owned_gate_receipt=r['AuditMonotoneConnector']['receipt'])
write(root/'TARGET_FREEZE.json',freeze)
for n in ['01','02','03','04']:
 p=root/f'CHECKPOINT{n}.json';d=json.loads(p.read_text());d.setdefault('original_author_checkpoint_status',d['status']);d.update(final_status=status,all_owned_gate_receipt=r['AuditMonotoneConnector']['receipt'],expanded_consumer_receipt=r['MonotoneConnectorConsumers']['receipt'],remaining_gap_for_checkpoint=None);write(p,d)
theorems={
 'raw_full':'Poincare4D.MonotoneConnectorMain.actualMonotoneConnectorTarget_holds',
 'raw_local':'Poincare4D.MonotoneConnectorLocal.actualLocalVelocityExtensionTarget_holds',
 'velocity_rate':'Poincare4D.MonotoneConnectorArc.velocity_unit_rate',
 'prescribed_partition':'Poincare4D.MonotoneConnectorField.exists_prescribed_negative_seed',
 'actual_compact_unit_field':'Poincare4D.MonotoneConnectorNormalize.exists_prescribed_interior_field',
 'exact_full_consumer':'Poincare4D.MonotoneConnectorConsumers.exact_raw_connector_target',
 'expanded_original_consumer':'Poincare4D.MonotoneConnectorConsumers.expanded_original_monotone_connector_consumer',
 'provided_arc_first_hit':'Poincare4D.MonotoneConnectorConsumers.provided_arc_descent_first_hit'}
gap={'status':'OPEN','not_a_raw_final_input':True,
 'first_missing_consumer':'Produce an actual original-g monotone connector gamma between the selected ORIGINAL model collars, with the required endpoint markings and jets/velocities matching the retained local model pushes. Assemble this field with those retained model fields and supply the family/basin/good-pair data required by the intended cancellation consumer.',
 'why_not_closed':'The given honest monotone curve is an input here. No theorem produces it for the selected global good pair, identifies its endpoints with actual model collars, or makes the new field agree with all old model fields on protected collar neighbourhoods. One prescribed orbit does not by itself supply an entire protected family or basin.'}
outside=['existence/marking of the original monotone connector between selected model collars','retention/gluing of old local model pushes and protected collar data','family/basin/good-pair selection and its cancellation interface','global normalization/relative low-high cancellation/proper scheduling','Whitney framing/DET/M3','SAME-W global proper product and original topological Poincare theorem']
rows='\n'.join(f"| {m} | build/{pathlib.Path(d['receipt']).name} | 0 |"for m,d in r.items())
failrows='\n'.join(f"- build/{pathlib.Path(p).name}"for p in v['failure_receipts'])
report=f'''# Actual original-g monotone connector — proved

{status}. Both pre-proof frozen raw targets are proved; no temporary Core success hypothesis or remaining proof gap occurs in either target. The original global Poincare theorem is not claimed. Root contract1286bddc9a5a9a111eacd486088cd38d104ca41a and predecessor host1f8d89bfd14810fd89aad80b5ab4639b4bd3d305 are user-reported. No Git command was used; coordinator commit remains pending.

## Raw statement and actual result

SAME OriginalMorseData D₀ supplies original smooth g and compact sublevels on SAME actual W=CappedCylinder U. Inputs are an open O of actual native interior/noncritical points, real a<b, positive delta, an original curve gamma:ℝ→W smooth on an OPEN neighbourhood J of Icc(a-delta)(b+delta), with gamma(t)∈O and g(gamma(t))=t on that whole enlarged interval. This is a genuine prescribed monotone curve input. No successful field, orbit, flow, flowbox, tubular certificate, global GradientLikeStrip, wide-band end regularity or Boundaryless W is assumed. Target002 compiled before any owned proof module; its bytes remain unchanged.

The theorem internally constructs an actual globally native-smooth field A.V with compact support inside O, an OPEN A.N containing gamma''Icc a b and contained O, and dg(A.V)=1 on A.N in BOTH native and five models. At EVERY t∈Icc a b, A.V(gamma(t)) is the actual mfderiv of gamma applied to 1. Existing native compact-support completeness produces the actual complete jointly smooth flow F on SAME W. It is zero/stationary on a whole OPEN neighbourhood of BOTH physical ends, for ALL real times.

For every s,t∈Icc a b, F.flow(t-s)(gamma(s))=gamma(t). For EVERY r∈uIcc 0 (t-s), the parameter s+r lies in Icc a b and F.flow r(gamma(s))=gamma(s+r). These are whole closed-interval statements in either time orientation, with endpoints included. The result covers arbitrary finite length b-a along the PROVIDED arc; it does not infer monotonicity or an orbit from an arbitrary bounded continuous path.

## Actual construction checkpoints

1. The old-height equation makes gamma injective on the enlarged interval. Smoothness gives compactness of the actual central trace. The genuine manifold chain rule applied to g∘gamma=id near each central parameter gives dg(gamma')=1; no velocity-rate condition is added as a premise.
2. At an arc point choose the actual native TANGENT-BUNDLE chart/trivialization. Let velocity(s)=⟨gamma(s),mfderiv(gamma)(s)(1)⟩. It is genuinely smooth by the tangent-map theorem. On an actual open ambient room where x and gamma(g x) lie in that trivialization and g x∈J, transport the coordinate velocity at gamma(g x) back to the tangent fiber at x. At every central arc point in the room, g(gamma(s))=s makes the transported value EXACTLY gamma'(s). The smooth rate equals1 at the centre; its positive locus gives an actual open positive-rate room inside O. This proves the frozen local target from raw inputs.
3. Normalize each local field to rate -1 and negative prescribed velocity. Reuse the existing native constrained compact partition, with sigma compactness derived from D₀.sublevels. The constraints indexed by an actual fiber point and continuous linear form are (l(velocity))*dg-l on that fiber, zero elsewhere; they need no spurious smoothness assumption. Every active local field satisfies them along the central trace. The assembled seed Z has rate -1 there, and separating continuous linear forms prove Z(gamma(t))=-gamma'(t). This preserves the ENTIRE tangent vector, not only its g derivative.
4. The actual global smooth rate R=dg(Z) is nonzero on the compact trace. An actual compact buffer and cutoff inside O∩{{R≠0}} yield V=phi·R⁻¹·Z. The native section cutoff theorem proves global smoothness despite the zero extension outside the support. The field has rate1 on the OPEN buffer, compact prescribed support, and EXACT gamma velocity on the trace. Interiority of O gives a true whole-end zero room. Both-model rates are transported using the existing exact native/five API.
5. Apply this construction to the slightly enlarged central arc [a-delta/2,b+delta/2], with margin delta/2. Reinterpret the output field for the original smaller trace. The same gamma is an actual integral curve on the OPEN enlarged time interval, which contains BOTH original endpoints. Existing boundary-valid native uniqueness identifies it with the actual shifted complete flow on the WHOLE requested closed interval. No claim that equality only on an open central interval automatically includes its endpoints is used.

The expanded original consumer spells out the literal open J/smooth/height hypotheses and exports literal vector and point functions, compact support, both-model rates, full velocity prescription, complete native/five integral and smooth action laws, both ends and whole intermediate tracking. The additional provided_arc_descent_first_hit consumer proves: time b-a>0; F.flow(-(b-a))(gamma b)=gamma a; for every r∈Icc 0(b-a), F.flow(-r)(gamma b)=gamma(b-r), stays in the actual COMPACT curve trace, and has original height b-r; before that endpoint the height is strictly greater than a. Thus finite first hitting of the OLD lower level along the PROVIDED arc is proved, without any arbitrary prescribed-collar gluing claim.

## Official435 receipts and all-owned gate

| Module | Current source-bound receipt | Exit |
|---|---|---|
{rows}

Compiler: {v['official_compiler']['version_output']}. All {v['owned_declaration_count']} owned declarations across {v['owned_module_count']} modules pass std3/safety, including {v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated declarations (overlapping subsets). Every transitive axiom dependency of every owned declaration is checked against propext/Classical.choice/Quot.sound. The gate rejects owned axioms, unsafe/partial declarations and implementedBy overrides, requires nonempty coverage of EVERY owned source module, and verifies the exact raw local/full consumers plus the expanded original and real first-hit consumers.

build/verification.json checks {v['compiler_attempts_checked']} actual bounded compiler attempts, target-before-proof chronology, current source/object and immutable source snapshot/log/environment hashes, all audit counts and selected named suppliers. Builds enforce official435, autoImplicit=false, finite heartbeats and 240-second timeout. All {len(v['failure_receipts'])} failed attempts remain with original snapshots/logs:

{failrows}

The failures were concrete elaboration/proof issues: Target001 needed an explicit real scalar for the positive-rate comparison; Arc001 needed function-composition unfolding for the chain-rule rewrite; Local001 needed an explicit product model for trivialization smoothness; Field001 needed fiber-indexed continuous forms and inv₀ instead of the Lie-group inverse; Normalize001 needed the correct open-nonzero preimage lemma; Main001–004 needed precise real tangent/linear-map scalar handling in the integral-curve criterion. The final sources have later exit0 receipts and no sorryAx. Harmless unused-variable/section/tactic/style and legacy deprecation lints remain.

Selected inherited sources/objects and available source-matching success receipts are hash-bound in environment/supplier_bindings.json. Legacy missing source+selected-object receipts are recorded as explicit binding limits; no historical hashes are invented. The previously inherited CappedNativeCompleteness binding limit remains, and the newly directly used native gluing/uniqueness supplier banks are checked without a dependency rebuild. All imported axiom consequences actually used by owned proofs are checked by the gate. This is not a source rebuild of the entire dependency closure.

## Honest remaining DAG

The next missing input is an ACTUAL original-g monotone connector between the selected original model collars, with endpoint markings and velocities/jets matching the retained local model pushes. This packet does not prove that such a connector has been produced for the global good pair. It also does not glue this new field to every retained original model field on protected collar neighbourhoods. One prescribed orbit does not itself produce the family/basin data required for the actual cancellation consumer.

Remaining DAG: produce/mark original monotone connector and collar compatibility → glue while retaining original model fields → protected family/basin/good-pair and cancellation interface → global relative cancellation/normalization and proper scheduling → Whitney framing/DET/M3/marked middle geometry → SAME-W global proper product → original topological Poincare. Finite passage and old-level first hitting along the PROVIDED arc are now proved; global connector selection and protected model retention remain separate genuine obligations.

## Handoff and commit packet

TARGET_FREEZE.json, CHECKPOINT01–04.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json record the source-faithful checkpoints and receipts. build/PACKET_CHECK.json verifies final manifest hashes and scope coverage; it is a metadata receipt, not a Lean compiler receipt. All new writes are confined to actual_monotone_connector. Predecessors and all failure receipts remain preserved. No Git, new models, push, foreign/integration writes or account/API/billing changes occurred. Coordinator commits after this handoff; no new SHA is claimed.
'''
(root/'REPORT.md').write_text(report)
base=root.parent/'interior_corridor_unit_flow'
taskpath=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks')/task/'TASK.md'
APIs=[taskpath,base/'source/InteriorCorridorTarget.lean',base/'source/InteriorCorridorField.lean',base/'source/InteriorCorridorFlow.lean',root.parent/'native_local_rate_normalization/source/NativeLocalRateCutoff.lean',worktree/'research/terminal_codex_wave_20261018/proper_joint_handles/resume-008/NativeConstrainedFieldGluing.lean',worktree/'research/terminal_codex_wave_20261018/proper_joint_handles/resume-004/NativeFlowUniqueness.lean']
bindings=json.loads((root/'environment/supplier_bindings.json').read_text())
p={'task':task,'scope':str(root),'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'root_contract_user_reported':'1286bddc9a5a9a111eacd486088cd38d104ca41a','prior_host_commit_user_reported':'1f8d89bfd14810fd89aad80b5ab4639b4bd3d305','theorems':theorems,
 'target_freeze':refs(root/'TARGET_FREEZE.json'),'checkpoints':[refs(root/f'CHECKPOINT{n}.json')for n in ['01','02','03','04']],
 'raw_inputs':freeze['raw_inputs'],'excluded_raw_inputs':freeze['excluded_raw_inputs'],
 'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'remaining_application_gap':gap,'outside_scope':outside,
 'named_original_apis':[refs(p)for p in APIs],'owned_sources':[refs(p)for p in sorted((root/'source').glob('*.lean'))],
 'imports':{p.stem:re.findall(r'^import\s+(\S+)',p.read_text(),re.M)for p in sorted((root/'source').glob('*.lean'))},
 'owned_receipts':r,'official_compiler':v['official_compiler'],'environment':refs(root/'environment/environment.json'),'build_wrapper':refs(root/'environment/build.py'),
 'build_bounds':{'timeout_seconds':240,'autoImplicit':False,'finite_heartbeats':True},'verification':refs(root/'build/verification.json'),
 'audit_counts':{k:v[k]for k in ['owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count','module_counts']},
 'compiler_attempts_checked':v['compiler_attempts_checked'],'failed_compiler_receipts':[refs(pathlib.Path(p))for p in v['failure_receipts']],
 'supplier_binding_verification':v['supplier_binding_verification'],'legacy_binding_note':bindings['schema_note'],
 'report':refs(root/'REPORT.md'),'commit_sha':None,'commit_policy':'No Git; coordinator commits; authorized consecutive actual checkpoints completed without ordinary review wait.','no_models_or_push_or_foreign_writes':True}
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
