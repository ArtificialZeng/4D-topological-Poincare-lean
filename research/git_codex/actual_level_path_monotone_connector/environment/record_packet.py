#!/usr/bin/env python3
"""Record actual Lean construction checkpoints and explicit residual leaves."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
refs=lambda p:{'path':str(p),'sha256':sha(p)}
write=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=json.loads((root/'build/verification.json').read_text());assert v['status']=='PASS'
r=v['current_successful_receipts'];task='CX-CODEX1-ACTUAL-LEVEL-PATH-MONOTONE-CONNECTOR'
status=f"TRUE_LEVEL_PATH_CONNECTOR_AND_PROTECTED_PASSAGE_PROVED; ALL{v['owned_declaration_count']}_STD3_SAFETY_PASS"
freeze=json.loads((root/'TARGET_FREEZE.json').read_text());assert freeze['source_sha256']==sha(root/'source/LevelPathTarget.lean')
freeze.setdefault('original_pre_proof_freeze_status',freeze['status'])
freeze.update(status=status,remaining_gap_for_frozen_targets=None,temporary_core_hypotheses=[],current_successful_receipts=r,all_owned_gate_receipt=r['AuditLevelPath']['receipt'])
write(root/'TARGET_FREEZE.json',freeze)
for n in ['00','01','02']:
 p=root/f'CHECKPOINT{n}.json';d=json.loads(p.read_text());d.setdefault('original_author_checkpoint_status',d['status']);d.update(final_status=status,all_owned_gate_receipt=r['AuditLevelPath']['receipt'],expanded_consumer_receipt=r['LevelPathConsumers']['receipt'],remaining_gap_for_checkpoint=None);write(p,d)
write(root/'CHECKPOINT03.json',{'status':status,'claims':['exact two raw targets and expanded ordinary-path/original-field consumer','all-owned private/generated transitive std3 and safety'],'current_successful_receipts':r,'verification':refs(root/'build/verification.json'),'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'commit_sha':None})
theorems={
 'actual_arc_construction':'Poincare4D.LevelPathConnector.derive_connector',
 'raw_arc_target':'Poincare4D.LevelPathConnector.actualLevelPathConnectorTarget_holds',
 'original_band_rate':'Poincare4D.LevelPathPlacement.band_field_rate',
 'internally_chosen_endpoint_width':'Poincare4D.LevelPathPlacement.choose_endpoint_width',
 'derived_original_germs':'Poincare4D.LevelPathPlacement.derive_endpoint_germs',
 'raw_protected_target':'Poincare4D.LevelPathMain.actualLevelPathProtectedTarget_holds',
 'exact_arc_consumer':'Poincare4D.LevelPathConsumers.exact_raw_connector_target',
 'exact_protected_consumer':'Poincare4D.LevelPathConsumers.exact_raw_protected_target',
 'expanded_original_consumer':'Poincare4D.LevelPathConsumers.expanded_level_path_original_field_consumer'}
gap={'status':'OPEN','not_a_hidden_success_input':True,
 'allowed_residual_leaves':['Existence of an ordinary globally smooth path alpha in the actual reference level c, interior for u in [0,1], with the required endpoint values.','Choice of actual regular band transport B agreeing literally with the ORIGINAL endpoint model fields on explicit disjoint open neighborhoods of its two transported endpoint points.'],
 'first_missing_consumer':'Supply those two honest placement leaves for the selected original critical pair, and retain the full required ORIGINAL model BALLS plus protected family/basin data needed by the actual cancellation interface.',
 'why_not_closed':'This packet produces the monotone curve, its velocity compatibility, a positive margin, short endpoint intervals, actual OriginalEndpointGerms and the complete protected connector from these lower-level inputs. It does not infer the ordinary path from arbitrary connectivity/contractibility, produce original-field agreement for an arbitrary B, select or reach a critical pair, or convert one orbit into a family/basin.'}
outside=['supply the ordinary reference-level path and compatible original-field placement for the selected critical pair','full ORIGINAL model BALL retention and protected family/basin/cancellation interface','proper global cancellation, scheduling and index normalization','Whitney framing/DET/M3','SAME-W global proper product and original topological Poincare theorem']
rows='\n'.join(f"| {m} | build/{pathlib.Path(d['receipt']).name} | 0 |"for m,d in r.items())
failrows='\n'.join(f"- build/{pathlib.Path(p).name}"for p in v['failure_receipts'])
report=f'''# Actual ordinary level path to protected monotone connector — proved

{status}. Both pre-proof frozen raw targets are proved, with no temporary Core success hypothesis and no proof gap in this packet. Root contract6c56e4447817a9fbad9d341f8ea1bafe7e64df39 and predecessor hostdbbe4dbd5da6b27035be9f9554d786a432915b3b are user-reported. No Git command was used; new coordinator commit is pending. The original topological Poincare theorem is not claimed.

## Exact raw inputs

The SAME OriginalMorseData D₀, SAME actual W=CappedCylinder U and original g are retained. Input R is the actual three-stratum RegularBand on [l,h], and B is the already proved SmoothTransportFamily U g D₀.smooth l h R. The proof uses its actual dynamics, compact smooth native field, globally complete jointly smooth flow, physical-end preservation and precise interval value law. Required scalar placement is l<a<b<h and c∈[l,h].

The new path input is only alpha:Real→W, globally native smooth, with g(alpha u)=c and alpha u interior for u∈[0,1], alpha0=x0 and alpha1=x1. Its derivative, injectivity or endpoint hitting is not assumed. The path may have stationary points or self-intersections in its reference level. The second checkpoint additionally takes the ORIGINAL globally native-smooth fields X0/X1 and disjoint OPEN H0/H1 containing B.dynamics.flow x0(c-a) and B.dynamics.flow x1(c-b), respectively. On every point of Hi, Xi=B.dynamics.field literally. No MonotoneArc, supplied desired curve, successful velocity compatibility, OriginalEndpointGerms, eta, short-trajectory containment, desired assembled field/flow or endpoint-hitting certificate is a raw input. The input band dynamics is the explicitly authorized actual old transport, not a hidden new desired connector flow.

Target001 compiled exit0, then TARGET_FREEZE.json and CHECKPOINT00.json were written before creating any owned proof source. The target source has not changed.

## Checkpoint1: literal actual curve and positive margin

Set rho=(b-a)/4>0 and theta(t)=Real.smoothTransition((t-(a+rho))/((b-a)/2)). This is a genuine globally smooth scalar function, takes values in [0,1], equals0 for every t<a+rho, and equals1 for every t>b-rho. The inequalities are strict, so the plateaus are full open parameter intervals containing a and b. The literal new curve is

```text
gamma(t) = B.dynamics.flow (alpha(theta(t))) (c-t).
```

Joint smoothness of the actual old flow and smoothness of alpha/theta prove global native smoothness. For every t in the OPEN original band (l,h), the input path point has height c in the CLOSED transport band and the target height is c-(c-t)=t in that band. These are precisely the two premises of B.dynamics.value; the result is g(gamma t)=t, with the actual sign c-t. Physical-end membership is preserved by B.dynamics.ends. Since every alpha(theta(t)) is an actual interior point, gamma(t) is interior. Hence the curve lies in the literal room O=g⁻¹((l,h))∩nativeModel.interior W. The room is genuinely open; R supplies its noncriticality. No Boundaryless instance for W is introduced.

The actual height identity on (l,h) proves injectivity there. Differentiating that identity gives dg(gamma'(t))=1. This is proved with the actual native manifold chain rule, not a Euclidean surrogate. It implies the derivative Real→TangentSpace nativeModel(gamma t) is injective; its domain is one dimensional, so this is the asserted rank-one conclusion, including the points where alpha or theta has zero derivative.

Choose delta=min(a-l,h-b)/2>0. The entire enlarged CLOSED [a-delta,b+delta] lies in the OPEN band. Global smoothness, height and confinement therefore produce the genuine MonotoneArc record with a strictly positive endpoint margin. On the whole open plateaus gamma(t) equals B.dynamics.flow x0(c-t) or B.dynamics.flow x1(c-t), respectively. Actual integral-curve time reversal and local equality of curves prove gamma'(t)=-B.dynamics.field(gamma t) on those plateaus. Endpoint values alone are not used as a substitute for this open germ/derivative statement.

## Checkpoint2: derive placements, then full protected passage

The original band field's rate is not an extra premise. For x with l<g(x)<h, the old value law holds for all sufficiently small signed times s because g(x)-s remains in the band. Differentiate g(B.dynamics.flow x s)=g(x)-s at s=0 and use the actual integral-curve derivative and zero-time law. This gives dg(B.dynamics.field)(x)=-1 on the OPEN band.

Restrict the honest original placements to

```text
U0 = H0 ∩ O ∩ g⁻¹((-infinity,a+rho)),
U1 = H1 ∩ O ∩ g⁻¹((b-rho,+infinity)).
```

They are actual disjoint open subsets of O. The curve's endpoint plateau equations prove gamma(a)∈U0 and gamma(b)∈U1. Continuity into both OPEN sets gives actual positive real ball radii e0/e1 about a/b. ONE internally chosen eta=min(min(e0,e1),rho)/2 is positive, less than rho, has 2eta<b-a, and gives gamma''[a,a+eta]⊆U0 and gamma''[b-eta,b]⊆U1 on the whole closed short intervals. This construction needs only endpoint placement; any larger open trajectory placement implies these point premises. No desired short-trajectory certificate is assumed.

Literal Xi=B.field on Hi and the derived open-band rate give strict negative old-g derivative on Ui. If any central gamma(t) lies in Ui, its actual height t forces t onto the appropriate plateau. The already proved plateau derivative then gives Xi(gamma(t))=-gamma'(t). This constructs the actual OriginalEndpointGerms record internally, including compatibility at EVERY possible central intersection with Ui, not only along the short designated interval.

The proven actualProtectedConnectorTarget is now genuinely consumed with this derived arc, the actual open interior/noncritical room and these newly derived germs. It outputs a compact globally smooth native field Y supported in O, a strictly descending open room N containing the entire central curve, literal Y=Xi on full open buffers Ei containing the short endpoint traces, and a genuine globally COMPLETE jointly smooth flow Psi on SAME W. The output retains the exact native/five field conversion, both-model integral-curve laws and smoothness, and strict negative rate in both models. Original field speeds on Ei are retained; no speed normalization of Xi is performed.

For every s,t∈[a,b], Psi(s-t)(gamma s)=gamma t. For the entire signed closed intermediate interval r∈uIcc0(s-t), the parameter s-r stays in [a,b], the actual orbit equals gamma(s-r), and original height equals s-r. For each s∈(a,b], time s-a>0 is the finite first lower hit gamma(a), the whole prior CLOSED segment lies in the actual compact curve trace and every earlier Ico height is strictly greater than a. Both physical ends have a true OPEN stationary neighborhood for all real times. These are actual produced dynamics, not flow-success premises.

## Exact consumers and official435 gate

The exact raw arc and protected target consumers compile. The expanded consumer spells out the ordinary path's smoothness, level/interior placement and endpoint values, all original field smoothness/placement/equality premises, then exposes literal Y/Psi, full open germs, support, both-model dynamics, end stationarity, whole closed orbits and finite first hitting. It contains no input MonotoneArc or OriginalEndpointGerms.

| Module | Current source-bound receipt | Exit |
|---|---|---|
{rows}

Compiler: {v['official_compiler']['version_output']}. All {v['owned_declaration_count']} owned declarations across {v['owned_module_count']} modules pass std3/safety, including {v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated declarations (overlapping subsets). The gate enumerates owning modules with exporting disabled, checks all transitive axiom dependencies against propext/Classical.choice/Quot.sound, rejects owned axioms, unsafe/partial declarations and implementedBy overrides, requires nonempty coverage of every owned module, and checks the exact raw and expanded consumer names.

build/verification.json checks all {v['compiler_attempts_checked']} actual compiler attempts, every source snapshot/log/environment hash, current source/object bindings, pre-proof target chronology, audit counts and selected read-only suppliers. Every new build uses official435, autoImplicit=false, finite heartbeats and a240-second timeout. All {len(v['failure_receipts'])} failed compiler attempts and their original source snapshots/logs are preserved:

{failrows}

Arc001–002 exposed composition elaboration, unspecified differentiability order in the interior-open theorem, real/native tangent aliases and dependent endpoint rewriting. Arc003 fixes them with an explicit smooth pair, explicit order infinity, concrete native-coordinate linear maps for the rank proof, and explicit endpoint equality. Placement001–002 exposed the real tangent alias's equality/order instance inference and affine-derivative elaboration; Placement003 uses an explicit real equality and actual derivative proof, and exits0. No proof hole or nonstandard axiom remains in current sources. Any provisional sorryAx error-recovery print exists only in archived failed compiler logs. Harmless unused-section-variable and target-binder lints remain.

Selected supplier current source/object hashes and available actual source-matching exit0 receipts are recorded in environment/supplier_bindings.json. New immediate ProtectedConnector Target/Field/Flow/Main suppliers are bound to their actual current source+selected-object receipts. The actual band API's legacy source-matching receipts are also retained; their older receipt formats do not record historical object/log/snapshot hashes, and current hashes are marked as current rather than invented historical evidence. Inherited missing source+selected-object receipts remain explicit for CappedNativeCompleteness, NativeConstrainedFieldGluing and NativeFlowUniqueness. No unchanged baseline or whole dependency closure was rebuilt. Imported axiom consequences actually used by this packet pass the new transitive gate; this is not a full dependency-source rebuild or independent mathematical semantic review.

## Honest residual leaves and remaining DAG

The previous MonotoneArc and original along-curve velocity-compatibility leaves are closed by the actual lower-level construction in this packet. Two explicit residual application leaves remain: (1) the required ordinary smooth reference-level interior path with its marked endpoint values, and (2) choice/placement of the actual old band transport agreeing with the ORIGINAL endpoint model fields on the stated disjoint open neighborhoods. Neither follows here from arbitrary connectivity, whole-W contractibility or an arbitrary transport choice. These are openly named hypotheses, not hidden desired connector success.

The next actual selected-pair consumer must supply those leaves and retain full required ORIGINAL model BALLS plus protected family/basin data. This theorem retains full OPEN field germs; it does not assert retention of whole model balls, produce an all-pair selection, or promote a single orbit to basin/family/cancellation data.

Residual DAG: ordinary reference-level path + compatible original-field band placement for selected pair → full ORIGINAL model BALL retention and protected family/basin/cancellation interface → actual cancellation, index normalization and proper global scheduling → Whitney framing/DET/M3 → SAME-W global proper product → original topological Poincare. The exact two frozen local targets and both authorized checkpoints are proved.

## Handoff

TARGET_FREEZE.json, CHECKPOINT00–03.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json bind the packet. build/PACKET_CHECK.json checks final metadata hashes and scope coverage, separately from the actual compiler receipts. New writes are confined to actual_level_path_monotone_connector. All sealed predecessors and failed attempts are preserved. No Git, new model, foreign/integration write, push, account/API/billing/security change occurred. The coordinator will commit; no new commit SHA is claimed.
'''
(root/'REPORT.md').write_text(report)
taskpath=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks')/task/'TASK.md'
APIs=[taskpath,root.parent/'actual_regular_level_smooth_transport/NativeSmoothRegularFlow.lean',root.parent/'actual_regular_level_smooth_transport/ActualSmoothLevelTransport.lean',root.parent/'actual_monotone_connector/source/MonotoneConnectorTarget.lean',root.parent/'actual_monotone_connector/source/MonotoneConnectorArc.lean',root.parent/'actual_protected_connector_germs/source/ProtectedConnectorTarget.lean',root.parent/'actual_protected_connector_germs/source/ProtectedConnectorMain.lean']
bindings=json.loads((root/'environment/supplier_bindings.json').read_text())
p={'task':task,'scope':str(root),'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'root_contract_user_reported':'6c56e4447817a9fbad9d341f8ea1bafe7e64df39','prior_host_commit_user_reported':'dbbe4dbd5da6b27035be9f9554d786a432915b3b','theorems':theorems,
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
 'report':refs(root/'REPORT.md'),'commit_sha':None,'commit_policy':'No Git; coordinator commits; authorized consecutive checkpoints completed without ordinary review wait.','no_models_or_push_or_foreign_writes':True}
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
