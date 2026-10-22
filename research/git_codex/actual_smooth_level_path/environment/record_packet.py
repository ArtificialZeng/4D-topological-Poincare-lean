#!/usr/bin/env python3
"""Record the actual continuous-to-smooth level proof and exact residual DAG."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
refs=lambda p:{'path':str(p),'sha256':sha(p)}
write=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=json.loads((root/'build/verification.json').read_text());assert v['status']=='PASS'
r=v['current_successful_receipts'];task='CX-CODEX1-ACTUAL-SMOOTH-LEVEL-PATH'
status=f"TRUE_CONTINUOUS_LEVEL_PATH_SMOOTHING_AND_PROTECTED_PASSAGE_PROVED; ALL{v['owned_declaration_count']}_OWNED_PLUS_{v['reused_path_modules_std3_safety']['declaration_count']}_REUSED_STD3_SAFETY_PASS"
freeze=json.loads((root/'TARGET_FREEZE.json').read_text());assert freeze['source_sha256']==sha(root/'source/SmoothLevelTarget.lean')
freeze.setdefault('original_pre_proof_freeze_status',freeze['status'])
freeze.update(status=status,remaining_gap_for_frozen_targets=None,temporary_core_hypotheses=[],current_successful_receipts=r,all_owned_gate_receipt=r['AuditSmoothLevel']['receipt'])
write(root/'TARGET_FREEZE.json',freeze)
for n in ['00','01','02']:
 p=root/f'CHECKPOINT{n}.json';d=json.loads(p.read_text());d.setdefault('original_author_checkpoint_status',d['status']);d.update(final_status=status,all_owned_gate_receipt=r['AuditSmoothLevel']['receipt'],expanded_consumer_receipt=r['SmoothLevelConsumers']['receipt'],remaining_gap_for_checkpoint=None);write(p,d)
write(root/'CHECKPOINT03.json',{'status':status,'claims':['exact three raw targets and expanded continuous-level/original-field consumer','all-owned private/generated transitive std3 and safety','all declarations of the two unchanged reused sitting-instant APIs pass std3 and safety'],'current_successful_receipts':r,'verification':refs(root/'build/verification.json'),'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'commit_sha':None})
theorems={
 'actual_local_chart_paths':'Poincare4D.SmoothLevelLocal.local_reach',
 'connected_continuous_path_produces_smooth_reachability':'Poincare4D.SmoothLevelReach.reach_of_continuous_path',
 'generic_raw_smoothing':'Poincare4D.SmoothLevelReach.stationarySmoothPathTarget_holds',
 'actual_original_level_smoothing':'Poincare4D.SmoothLevelActual.actualSmoothLevelPathTarget_holds',
 'actual_complete_protected_passage':'Poincare4D.SmoothLevelMain.actualContinuousLevelProtectedTarget_holds',
 'exact_generic_consumer':'Poincare4D.SmoothLevelConsumers.exact_raw_stationary_target',
 'exact_actual_level_consumer':'Poincare4D.SmoothLevelConsumers.exact_raw_actual_level_target',
 'exact_protected_consumer':'Poincare4D.SmoothLevelConsumers.exact_raw_protected_target',
 'expanded_original_consumer':'Poincare4D.SmoothLevelConsumers.expanded_continuous_level_original_field_consumer'}
gap={'status':'OPEN','not_a_hidden_success_input':True,
 'allowed_residual_leaves':['Existence of a genuine CONTINUOUS path between the marked points within the correct SAME actual regular INTERIOR level g=c.','Choice/placement of the actual old band transport agreeing literally with the ORIGINAL endpoint model fields on the stated disjoint open neighborhoods.'],
 'closed_prior_leaf':'A supplied ordinary SMOOTH reference-level path is no longer a raw input. It is produced internally with exact level, endpoint values, interior confinement and stationary endpoint germs.',
 'first_missing_consumer':'Supply the continuous-level component path and compatible old-model band placement for the selected original critical pair; retain full required ORIGINAL model BALLS and produce protected families/basins needed by the actual cancellation interface.',
 'why_not_closed':'No path in a particular regular level is inferred from whole-W contractibility. No original-field placement for an arbitrary B, selected-pair reachability, full model-ball retention, family/basin or global cancellation is supplied by this local theorem.'}
outside=['continuous path in correct selected-pair regular interior level and original-field compatible band placement','full ORIGINAL model BALL retention and protected family/basin/cancellation interface','proper global cancellation, scheduling and index normalization','Whitney framing/DET/M3','SAME-W global proper product and original topological Poincare theorem']
rows='\n'.join(f"| {m} | build/{pathlib.Path(d['receipt']).name} | 0 |"for m,d in r.items())
failrows='\n'.join(f"- build/{pathlib.Path(p).name}"for p in v['failure_receipts'])
metadatafailrows='\n'.join(f"- build/{pathlib.Path(p).name}"for p in v['metadata_failure_receipts'])
report=f'''# Actual continuous regular-level path to protected smooth passage — proved

{status}. All THREE pre-proof frozen raw targets are proved with no temporary Core success hypothesis and no proof gap for this packet. Root contractdb2ee19bc992004b1ec1ed7026ef063457eb0bac is user-reported. The preceding actual_level_path_monotone_connector packet is host committed according to the user; no new host SHA was supplied or inferred. No Git command was used. The original topological Poincare theorem is not claimed.

## Exact raw inputs and closed leaf

CP1 is reusable on any finite-dimensional real smooth manifold N with model I, including manifolds WITH boundary. Input is an OPEN V whose points are ACTUAL I-interior points, and a genuine continuous Path p from x to y whose entire range lies in V. It produces alpha:Real→N, globally C-infinity, range inside V, and a positive eps with alpha(t)=x for EVERY t<eps and alpha(t)=y for EVERY t>1-eps. Thus both whole endpoint half-lines are contained in genuine open stationary rooms. There is no smooth path, smooth approximation theorem, finite chart chain, desired success certificate, injectivity or rank premise. No Boundaryless instance for N is needed.

CP2 retains the SAME OriginalMorseData D₀, SAME actual W=CappedCylinder U, original g and actual three-stratum RegularBand R on [l,h]. Input is a genuine continuous Path p:x0→x1 in W with g(p(t))=c and native interior p(t) for every t in unitInterval, where c∈[l,h]. It produces ambient-smooth alpha with g(alpha(t))=c and native interior alpha(t) for ALL real t, the original endpoint values, and full stationary open endpoint germs. The ordinary smooth LevelPath previously required by the connector is an OUTPUT.

The protected terminal additionally takes the actual SmoothTransportFamily B and original globally smooth fields X0/X1 agreeing literally with B.dynamics.field on explicit disjoint OPEN H0/H1 containing B.flow x0(c-a) and B.flow x1(c-b). These honest placement leaves remain explicit. No MonotoneArc, OriginalEndpointGerms, chosen short width, desired compact field, desired flow or hitting success is input. Target001 compiled exit0 and was frozen before any owned proof source was created. Its source bytes are unchanged.

## CP1: actual local construction and connected-image argument

At x∈V, actual interiority puts extChartAt I x(x) in the INTERIOR of the extended chart target. The actual inverse chart is continuous there. Choose a genuine positive chart-ball radius such that the whole ball lies in that target and its inverse lies in V. Continuity of the forward chart and its open source then gives an actual neighborhood of x whose chart values lie in the ball.

For each y in this neighborhood, set theta(t)=Real.smoothTransition(3t-1) and

```text
z(t) = (1-theta(t))*e(x) + theta(t)*e(y),
alpha(t) = e.symm(z(t)).
```

Both endpoint chart values lie in the same convex ball, so EVERY z(t) lies in the true inverse-chart domain and alpha(t) lies in V. The existing ContMDiffOn theorem for the actual extended inverse chart, composed with the globally smooth z, proves global smoothness. The scalar step is zero for t<1/3 and one for t>2/3. Actual chart inverse equations make alpha exactly x and y on these OPEN plateaus. Restricting to unitInterval produces a genuine Path with globally smooth constant extension and literal sitting instants.

Smooth reachability is defined using actual Paths with Path.IsContMDiffWithSittingInstants and range in V. Existing source-faithful sitting-instant reflexivity, reversal and concatenation are reused. They include actual global smoothness at concatenation times, not merely piecewise differentiability. The local chart construction proves each smooth-reachability class OPEN. Reversal and concatenation prove its relative complement V minus the class OPEN as well. The original continuous path has connected image, lies inside the union of these disjoint open sets, and meets the class at its starting point. It therefore lies entirely in that class, giving actual smooth reachability of its endpoint. No successful finite subdivision is supplied as a hypothesis.

Finally the existing withSittingInstants reparameterization gives a uniform concrete choice eps=1/3 for the output whole-real curve. Its range is unchanged and remains in V. This is an existence construction in the same path component; no closeness-to-p or specified homotopy theorem is claimed or needed.

The exact existing generic smoothing theorem was checked for first. Mathlib's SmoothApprox handles normed-space targets and does not supply this manifold-valued path conclusion. The existing DifferentialGeometry Path.Regularity and Path.Reparametrization modules supply the needed sitting-instant calculus, so those are reused unchanged instead of duplicating the infrastructure. Only their missing object files were compiled in this new scope with official435. Their source snapshots, logs and selected output hashes are preserved in ReusePathRegularity001 and ReusePathReparametrization001.

## CP2: genuine original level atlas and complete protected passage

Use the already proved canonical bandLevelChartedSpace on the literal FullLevel U g c and its actualFullLevel_isManifold and native inclusion theorem. Define the OPEN level subset V by pulling back the ACTUAL native interior of W under the continuous subtype inclusion. The existing actualFullLevel_boundary_iff identifies the level boundary with the actual bottom/top end union. Every w∈V is not in the native ambient boundary, hence not in that end union, hence not in the level boundary. The model's interior-versus-boundary theorem therefore proves that EVERY point of V is a genuine level-interior point.

This is a derived open restriction of the existing actual atlas; no replacement ambient W, fabricated Euclidean atlas or unjustified Boundaryless instance is introduced. The generic CP1 theorem already allows the actual level manifold WITH boundary and only needs its certified open interior subset.

Lift the original continuous p to the literal full level by its exact g=c equation. Its range lies in V by the given actual interior placement. Apply the newly proved CP1 theorem there, then compose the produced curve with the existing genuinely smooth native inclusion. The resulting alpha is globally ambient-smooth, stays exactly in g=c and in the actual interior for ALL real times, and retains both original endpoints and whole stationary endpoint germs. Smoothness of the level inclusion is used in its valid forward direction. No smoothness is inferred from arbitrary continuous ambient data.

Consume the previous actualLevelPathProtectedTarget with this INTERNALLY PRODUCED ordinary smooth LevelPath. That producer constructs the literal gamma(t)=B.dynamics.flow(alpha(theta(t)))(c-t), positive closed MonotoneArc margin, all open-band height/rank/confinement laws, literal old endpoint flow curves and velocities, actual short endpoint width, and OriginalEndpointGerms. It then genuinely consumes actualProtectedConnectorTarget, yielding a compact globally smooth SAME-W field Y supported in the actual open interior/noncritical band room, a complete jointly smooth SAME-W flow Psi, and literal Y=Xi on full OPEN endpoint buffers. Xi speeds are not normalized away.

The expanded consumer exposes original native/five fields, integral-curve laws and joint smoothness, negative rates in both models, actual support and open physical-end stationarity, whole closed-segment orbit equations and original-g clock. For each s∈(a,b], time s-a>0 is the finite first lower hit gamma(a), the entire prior closed segment lies in the actual compact trace, and all earlier Ico heights exceed a. These are produced outputs, not raw inputs.

## Exact consumers, official435 and all-owned gate

All three exact raw targets and an expanded original-data consumer compile. The latter spells out the raw continuous Path, exact level/interior placement, original fields and old band-field agreement, then exposes the constructed stationary smooth alpha and all protected dynamics. No smooth-path or approximation success premise remains.

| Module | Current source-bound receipt | Exit |
|---|---|---|
{rows}

Compiler: {v['official_compiler']['version_output']}. The all-owned gate checks EVERY {v['owned_declaration_count']} owned declaration across {v['owned_module_count']} modules, including {v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated declarations (overlap). It also separately checks ALL {v['reused_path_modules_std3_safety']['declaration_count']} declarations of the two unchanged reused path modules, including their generated declarations. All transitive axioms are among propext/Classical.choice/Quot.sound. Owned/reused axioms, unsafe/partial declarations and implementedBy overrides are rejected. Every owned and reused module has nonempty audited coverage. Exact generic, actual-level, protected and expanded consumer names are verified.

build/verification.json verifies all {v['compiler_attempts_checked']} compiler attempts, source snapshot/log/environment hashes, current owned source/object bindings, target-before-proof chronology, all audit counts, exact consumer names, the two new required unchanged-source compiles and all36 selected named supplier bindings. All new compiles enforce official435, autoImplicit=false, finite heartbeats and240-second timeout.

All {len(v['failure_receipts'])} failed compiler attempts and original snapshots/logs remain:

{failrows}

Local001 and Local002 caught Lean namespace resolution: adding the uncached DifferentialGeometry path objects exposed the new namespace root and initially hid older selected Morse objects. A read-only namespace forwarding overlay now preserves the FIRST actual inherited DifferentialGeometry bank at the three exact ancestor directories; only the two needed Path objects are newly compiled. No source/object in the inherited bank was modified or rebuilt. Local003 caught use of filter operations on set-membership hypotheses; Local004 fixes this with inter_mem and explicit filter_upwards. Current Lean sources have no proof hole or nonstandard axiom. Any provisional sorryAx error-recovery print is only in archived failed logs. Harmless unused-section-variable and raw-target-binder lints remain.

All metadata failures are also preserved:

{metadatafailrows}

The supplier collector first guessed a legacy .txt log filename. That guessed path was absent, producing the archived failure. The actual legacy logs exist as .log and the corrected collector binds them. No missing-log or historical object hash is fabricated: these old receipts lack historical object/log/snapshot hash fields, so new log/object hashes are explicitly CURRENT checks. The failure record retains its initial diagnosis; this paragraph records the correction.

The previous packet suppliers and actual level atlas/inclusion source APIs are bound to current source/object hashes and actual available source-matching success receipts. All33 of36 selected suppliers have such receipts. The three inherited missing current-source/selected-object success receipts remain explicit for CappedNativeCompleteness, NativeConstrainedFieldGluing and NativeFlowUniqueness. Existing transitive axiom consequences actually used here pass the new gate. No unchanged predecessor or complete dependency closure was rebuilt. This is not an independent mathematical semantic review or a full source-closure rebuild.

## Honest remaining DAG

The smooth ordinary reference-level path leaf is now CLOSED from a raw continuous interior-level path. The new explicit residual application leaves are (1) existence of that actual continuous path in the correct marked regular INTERIOR level component and (2) compatible choice/placement of the old actual band transport relative to the ORIGINAL model fields. Neither is inferred from whole-W contractibility, arbitrary ambient connectivity or an arbitrary B. The theorem provides no all-pair selection or original selected-critical-pair reachability claim.

Next DAG: supply the correct selected-pair continuous interior-level path + compatible original-field band placement → retain full ORIGINAL model BALLS and supply protected families/basins/cancellation interface → actual cancellation, proper scheduling and global index normalization → Whitney framing/DET/M3 → SAME-W global proper product → original topological Poincare. Full open field germs retained by this packet are not a claim that entire original model balls or protected families/basins have been supplied.

## Handoff

TARGET_FREEZE.json, CHECKPOINT00–03.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json record the actual proof checkpoints. build/PACKET_CHECK.json separately verifies final metadata hashes and complete scope coverage. New writes are confined to actual_smooth_level_path; all sealed predecessor sources/receipts remain intact. No Git, new model, foreign/integration write, push, account/API/billing/security change occurred. The coordinator will commit; commit_sha remains null.
'''
(root/'REPORT.md').write_text(report)
taskpath=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks')/task/'TASK.md'
dg=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
APIs=[taskpath,root.parent/'actual_level_path_monotone_connector/source/LevelPathTarget.lean',root.parent/'actual_level_path_monotone_connector/source/LevelPathMain.lean',root.parent/'actual_regular_middle_level_smooth/ActualFullLevelSmoothStructure.lean',root.parent/'actual_regular_middle_level_smooth_factor/ActualFullLevelSmoothFactor.lean',dg/'DifferentialGeometry/Topology/Manifold/Path/Regularity.lean',dg/'DifferentialGeometry/Topology/Manifold/Path/Reparametrization.lean']
bindings=json.loads((root/'environment/supplier_bindings.json').read_text())
p={'task':task,'scope':str(root),'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'root_contract_user_reported':'db2ee19bc992004b1ec1ed7026ef063457eb0bac','prior_host_commit_user_reported':'HOST COMMITTED; SHA not supplied in current task','theorems':theorems,
 'target_freeze':refs(root/'TARGET_FREEZE.json'),'checkpoints':[refs(root/f'CHECKPOINT{n}.json')for n in ['00','01','02','03']],
 'raw_inputs':freeze['raw_inputs'],'excluded_raw_inputs':freeze['excluded_raw_inputs'],
 'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'remaining_application_gap':gap,'outside_scope':outside,
 'named_original_apis':[refs(p)for p in APIs],'owned_sources':[refs(p)for p in sorted((root/'source').glob('*.lean'))],
 'imports':{p.stem:re.findall(r'^import\s+(\S+)',p.read_text(),re.M)for p in sorted((root/'source').glob('*.lean'))},
 'owned_receipts':r,'official_compiler':v['official_compiler'],'environment':refs(root/'environment/environment.json'),'build_wrapper':refs(root/'environment/build.py'),
 'build_bounds':{'timeout_seconds':240,'autoImplicit':False,'finite_heartbeats':True},'verification':refs(root/'build/verification.json'),
 'audit_counts':{k:v[k]for k in ['owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count','module_counts']},
 'reused_path_modules_std3_safety':v['reused_path_modules_std3_safety'],'required_unchanged_supplier_compiles':[refs(pathlib.Path(p))for p in v['required_unchanged_supplier_compiles']],
 'compiler_attempts_checked':v['compiler_attempts_checked'],'failed_compiler_receipts':[refs(pathlib.Path(p))for p in v['failure_receipts']],
 'metadata_failure_receipts':[refs(pathlib.Path(p))for p in v['metadata_failure_receipts']],
 'supplier_binding_verification':v['supplier_binding_verification'],'legacy_binding_note':bindings['schema_note'],'supplier_overlay':v['supplier_overlay'],
 'report':refs(root/'REPORT.md'),'commit_sha':None,'commit_policy':'No Git; coordinator commits; authorized consecutive checkpoints completed without ordinary review wait.','no_models_or_push_or_foreign_writes':True}
write(root/'PROVENANCE.json',p)
h={k:p[k]for k in ['task','scope','status','theorems','target_freeze','checkpoints','raw_inputs','excluded_raw_inputs','remaining_gap_for_frozen_targets','temporary_core_hypotheses','remaining_application_gap','outside_scope','owned_receipts','verification','audit_counts','report','commit_sha','commit_policy','reused_path_modules_std3_safety','required_unchanged_supplier_compiles','metadata_failure_receipts']};h.update(provenance=refs(root/'PROVENANCE.json'),final_manifest=str(root/'ARTIFACTS.json'));write(root/'HANDOFF_FINAL.json',h)
excluded={root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'}
files=sorted(p for p in root.rglob('*')if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts)
new_objects=sorted((root/'objects').glob('*.olean'))
for rp in v['required_unchanged_supplier_compiles']:
 rec=json.loads(pathlib.Path(rp).read_text());new_objects.append(pathlib.Path(rec['olean_path']))
m={'task':task,'scope':str(root),'status':status,'commit_sha':None,'no_git_used':True,
 'commit_paths':sorted(str(p.relative_to(worktree))for p in set(files)|excluded),
 'files':[{'path':str(p.relative_to(worktree)),'sha256':sha(p)}for p in files],
 'unhashed_self_and_generated_check_paths':sorted(str(p.relative_to(worktree))for p in excluded),
 'objects_not_requested_for_commit':[refs(p)for p in new_objects],
 'read_only_inherited_object_links_not_requested_for_commit':refs(root/'environment/supplier_overlay.json'),
 'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'remaining_application_gap':gap,'outside_scope':outside};write(root/'ARTIFACTS.json',m)
print(status)
