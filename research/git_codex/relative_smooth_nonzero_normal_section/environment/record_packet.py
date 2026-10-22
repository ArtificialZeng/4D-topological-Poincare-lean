#!/usr/bin/env python3
"""Seal actual relative smoothing proof and preserve the topological input boundary."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ref=lambda p:{'path':str(p),'sha256':sha(p)}
read=lambda p:json.loads(p.read_text())
write=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=read(root/'build/verification.json');assert v['status']=='PASS'
r=v['current_successful_receipts'];audit=r['AuditRelativeNormal']['receipt']
task='CX-CODEX1-RELATIVE-SMOOTH-NONZERO-NORMAL-SECTION'
status=f"TRUE_RELATIVE_SMOOTH_NONZERO_NATIVE_NORMAL_SECTION_ON_OPEN_ROOM_PROVED; ALL{v['owned_declaration_count']}_STD3_SAFETY_PASS"
freeze=read(root/'TARGET_FREEZE.json');freeze.setdefault('original_pre_proof_freeze_status',freeze['status'])
freeze.update(status=status,remaining_gap_for_frozen_targets=None,temporary_core_hypotheses=[],all_owned_gate_receipt=audit)
write(root/'TARGET_FREEZE.json',freeze)
for n in ['00','01','02']:
 p=root/f'CHECKPOINT{n}.json';d=read(p);d.setdefault('original_author_checkpoint_status',d['status'])
 d.update(final_status=status,all_owned_gate_receipt=audit,remaining_gap_for_checkpoint=None);write(p,d)
write(root/'CHECKPOINT03.json',{'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'exact_compact_open_expanded_and_empty_consumer_receipt':r['RelativeNormalConsumers'],
 'all_owned_gate_receipt':r['AuditRelativeNormal'],'verification':ref(root/'build/verification.json'),
 'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'commit_sha':None})
theorems={
 'variable_radius_convex_approximation':'Poincare4D.RelativeNormalApproximation.exists_smooth_section_variable_coordinate_approx',
 'local_native_to_pullback_bridge':'Poincare4D.RelativeNormalSupported.pullback_smoothOn_of_native',
 'genuine_supported_relative_blend':'Poincare4D.RelativeNormalSupported.smooth_supported_blend',
 'cp1_nonzero_on_compact':'Poincare4D.RelativeNormalCompact.relativeSmoothNonzeroOnCompactTarget_holds',
 'actual_bundle_nonzero_openness':'Poincare4D.RelativeNormalMain.isOpen_nonzero_section',
 'full_open_room_target':'Poincare4D.RelativeNormalMain.relativeSmoothNonzeroNormalTarget_holds',
 'exact_raw_compact_consumer':'Poincare4D.RelativeNormalConsumers.exact_raw_compact_target',
 'exact_raw_open_consumer':'Poincare4D.RelativeNormalConsumers.exact_raw_open_target',
 'expanded_original_consumer':'Poincare4D.RelativeNormalConsumers.expanded_original_relative_consumer',
 'empty_prescription_consumer':'Poincare4D.RelativeNormalConsumers.empty_prescription_consumer'}
gap={'status':'OPEN','not_a_hidden_success_input':True,
 'closed_by_this_packet':'An independently supplied actual continuous nonzero quotient section is converted to a genuine native smooth nonzero section on an actual open rank/interior room, retaining the independently prescribed native lift on an open neighborhood of the ENTIRE compact K.',
 'legitimate_explicit_topological_input':'Actual continuous nonzero sigma on S, and its actual quotient agreement with the independent original lift a on S intersect O.',
 'not_produced_here':'Whitney obstruction vanishing or existence of the required sigma for the actual prescribed geometric boundary class is NOT proved.',
 'separate_owners':['Internal bottom_support_hit: prescribed geometric Whitney line/corner class',
 'C3: open EqOn collars','C4: smooth normal thickening'],
 'further_leaves':['Actual prescribed geometric class and topological extension/obstruction compatibility',
 'Smooth framed Whitney disk and required tubular injectivity/embeddedness',
 'Whitney/DET and actual cancellation/basin/global scheduling obligations',
 'SAME-W proper product and original topological Poincare theorem']}
rows='\n'.join(f"| {m} | [build/{pathlib.Path(d['receipt']).name}](build/{pathlib.Path(d['receipt']).name}) | 0 |" for m,d in r.items())
failed='\n'.join(f"- [build/{pathlib.Path(p).name}](build/{pathlib.Path(p).name})" for p in v['failure_receipts']) or 'None.'
metafailed='\n'.join(f"- [build/{pathlib.Path(p).name}](build/{pathlib.Path(p).name})" for p in v['metadata_failure_receipts']) or 'None.'
report=f'''# Relative smooth nonzero native normal section — proved

{status}. Both exact pre-proof frozen raw targets are proved. There is no remaining proof gap for this packet and no temporary Core success hypothesis. The current root contract is the user-specified HEAD task, source-bound to its actual TASK.md hash without Git. Previous compact_prescribed_regular_band host commit 652317923ce0fdd9201edc5732c5ecd84c507668 is user-reported. No current commit SHA is claimed. The original topological Poincare theorem and Whitney obstruction vanishing are not claimed.

## Exact raw input and actual output

Keep the SAME smooth d:Complex→X in the original native four-dimensional atlas with boundary, Hausdorff X, compact S and ContractibleSpace S, and actual native derivative injectivity/interiority on S. The quotient is the literal DiskNormalQuotient d z. A continuous nonzero section sigma on S is EXPLICIT INPUT in the genuine canonical NormalTotal d S topology. It is independently supplied and is not required to be a basis vector or chosen from a free frame.

The independently prescribed a is an actual native tangent vector at d(z) for every z, smooth ONLY on the given OPEN O. Its actual quotient equals sigma at every z in S intersect O. K is an arbitrary actual compact subset of S intersect O and may be EMPTY. There is no supplied successful approximation, cutoff, global smoothness of a, desired nonzero smooth extension, globally fixed native tangent coordinates, or Boundaryless X input.

CP1 produces a native section v smooth on ALL Complex, with literal quotient nonzero at EVERY point of S, and OPEN N containing ENTIRE K, N contained in O, with exact native equality v(z)=a(z) for EVERY z in N. The full target produces actual OPEN Omega containing S, retains original derivative injectivity and native interiority throughout Omega, proves v native-smooth and its literal quotient nonzero throughout Omega, and produces OPEN N containing K inside O intersect Omega with the same exact equality. Sigma is not asserted to extend smoothly exactly away from the prescribed collar; nonzero approximation there is the actual conclusion.

## Source-varying approximation of the actual supplied sigma

Reuse the C4 global real-LINEAR quotient-coordinate producer internally from the RAW compact/contractible/rank/interior data, as in the sealed CD ALL22 packet. Its global coordinates e are on the ACTUAL quotient bundle; no global tangent-space norm or tangent trivialization is introduced. The independent sigma remains unchanged. Its coordinate center is c(z)=second coordinate of e(z,sigma(z)); genuine total-space continuity gives continuous c, and injectivity of the real-linear quotient coordinates gives c(z) nonzero.

Set the actual continuous positive radius r(z)=norm(c(z))/2. RelativeNormalApproximation generalizes the existing ConvexSectionApproximation to a continuous source-varying positive radius. The actual convex fiber constraint at a point z of S is the preimage of ball(c(z),r(z)) under the genuine surjective linear map L(z) from the native pullback tangent fiber to quotient coordinates. Off the CLOSED S there is no constraint. Convexity follows by linear preimage of a real convex ball.

Local smooth sections are actually produced by ContMDiffSection.exists_eq_at and the surjectivity of L. Their strict inequalities persist on genuine neighborhoods by continuity of both the coordinate error and varying radius. Off S, use the actual smooth zero section on its open complement. Mathlib exists_contMDiffSection_forall_mem_convex_of_local then constructs a genuine globally smooth section s of d*TX satisfying the strict coordinate ball inequality for the ACTUAL supplied sigma at every point of S. No desired approximation is an input. Source-varying constraints are imposed only on S, not on all of Complex or in fictitious global native coordinates.

## Relative patch with a smooth ONLY on O

The existing local compactness theorem exists_compact_between produces an actual compact C with K contained in interior C and C contained in O; this works for empty K. Apply the previously proved finite native compact cutoff supplier on C inside O. It produces smooth p valued in [0,1], with compact support inside O and p=1 on C. Thus interior C is a genuine OPEN plateau around every point of K. No openness of the level set p=1 is assumed, and no new generic cutoff proof is duplicated.

Prove the inverse local native/pullback smoothness bridge by using the genuine tangent and pullback trivializations: their fiber coordinates agree at the EXACT base point d(z). This turns the given native smoothness of a on O into smoothness of its actual pullback section on O. Mathlib ContMDiffOn.smul_section_of_tsupport proves p*a is globally smooth because support(p) lies in O; it does NOT require a globally smooth. The actual smooth vector-bundle sum gives

```text
v(z) = p(z) a(z) + (1-p(z)) s(z).
```

The previously proved CD pullback-to-native bridge proves that this is genuinely smooth in the original native tangent bundle with base point exactly d(z). No arbitrary fixed E4 representation of all tangent fibers is used.

Where p is active on S, its support places z inside O, where the actual quotient of a equals sigma. Therefore L(a)=c is the center of the SAME positive-radius ball that contains L(s). Convexity and the actual [0,1] cutoff weights put L(v) in that ball. Where p=0, use L(v)=L(s). Since radius is half the norm of the nonzero center, that ball excludes zero; the proof uses the strict inequality and norm nonnegativity explicitly. The literal native quotient of v is therefore nonzero on ALL S. On interior C, p=1 gives exact equality of the full native vectors v=a, including tangential components, not merely equality of quotient classes.

## Actual openness and full target

Use C3 regularRoom_of_native_rank to construct the actual open rank/interior room around S from the raw native derivative assumptions. Its original immersion charts produce the genuine canonical quotient bundle there. The native smooth v is continuous as an actual restricted pullback section, and the actual quotient map is continuous. Nonvanishing of one continuous section is proved OPEN using the bundle's local trivializations and real-linear coordinate equivalences, without requiring a global norm or substituting an abstract desired bundle.

The image of this nonzero locus under the open room's genuine open subtype embedding gives Omega. Nonzero on S proves S is contained in Omega, and Omega lies in the original regular room, so the original rank/interiority persist everywhere. Intersect the CP1 plateau with Omega to obtain the final OPEN N. Every point of K remains because K is contained in S. The native section is smooth there and has nonzero literal quotient throughout Omega. The C3 smooth quotient atlas is available but not reimplemented; continuity of its honest canonical underlying bundle already suffices for this openness step.

## Exact raw, expanded and empty consumers

Both frozen raw targets have direct exact consumers. The expanded consumer states every original datum explicitly and exposes the actual open Omega, original rank/interiority, native-smooth v, literal quotient nonvanishing throughout Omega, and exact v=a on OPEN N containing ENTIRE K inside O intersect Omega. It retains supplied continuous sigma and its compatibility as legitimate topological inputs.

The empty_prescription_consumer takes K=O=empty and a COMPLETELY ARBITRARY native section a, with NO smoothness hypothesis on a. The local smoothness and agreement hypotheses are discharged on the empty room, and the actual producer returns the genuine smooth nonzero section on an open neighborhood of S. Its N is forced empty by N contained in O. This checks that neither nonempty K nor global smoothness of a was silently added. Sigma continuity/nonzero and actual rank/interiority remain explicit.

## Official435 evidence and source binding

RelativeNormalTarget-001 compiled exit0 and was frozen before owned mathematical proof work. Target bytes are unchanged. All new compiles are source-bound, autoImplicit=false, finite heartbeats and a 240-second subprocess bound, including the all-owned audit. Inherited environment watchdog metadata does not override the actual local wrapper's 240-second bound. No unchanged supplier module or generic cutoff/clock/frame dependency was rebuilt, and no new namespace overlay was created.

| Module | Current source-bound receipt | Exit |
|---|---|---|
{rows}

Official compiler: {v['official_compiler']['version_output']}. The actual AuditRelativeNormal gate checks EVERY {v['owned_declaration_count']} owned declaration in all {v['owned_module_count']} modules, including {v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated declarations (overlap), with nonempty coverage in every owned module. All transitive axioms lie among propext/Classical.choice/Quot.sound. Owned axioms, unsafe/partial declarations and implementedBy overrides are rejected. Both exact raw targets, the expanded original consumer and the empty-prescription consumer are included by actual module ownership.

[build/verification.json](build/verification.json) checks all {v['compiler_attempts_checked']} actual compiler attempts, preserved snapshots/log/environment hashes, current source/object bindings, frozen-before-proof chronology, exact consumer names and all-owned coverage. It verifies {v['supplier_binding_verification']['supplier_count']} selected named supplier bindings, {v['supplier_binding_verification']['source_receipt_bound_count']} with actual source/selected-object matching success receipts. Four inherited Mathlib/DG APIs are separately pinned by current source/object hashes with their lack of source-bound historical receipts explicit: PartitionOfUnity, FiniteDimension, DifferentialGeometry.Bundle.Section and ContMDiffSection. No historical hash or independent full dependency rebuild is invented. This is author kernel/receipt evidence, not independent full mathematical semantic review.

All failed compiler attempts and their exact snapshots/logs remain:

{failed}

Supported001/002 caught native-versus-pullback type elaboration and the missing explicit scalar constant for 1-p. Compact001 caught simplification across those actual fiber identifications; the correction evaluates in genuine quotient linear coordinates first and handles the exact native plateau explicitly. Main001/002 caught the local trivialization coordinate rewrite and its implicit scalar argument. No mathematical input was strengthened by those corrections. Current successful sources have no proof hole or nonstandard axiom; any provisional error-recovery axiom output belongs only to preserved failed logs. Harmless unused-section-variable/style lints remain.

Metadata failures are separately preserved, never compiler receipts:

{metafailed}

## Honest remaining DAG and handoff

The relative REGULARITY obligation is CLOSED: given an actual continuous nonzero quotient section compatible with an independent locally smooth original lift, produce the actual relative smooth nonzero native section. This does NOT prove that the required continuous sigma exists for the actual geometric Whitney boundary class. The root's topological boundaryExtensionObstructionTarget criterion remains a criterion; this packet does not prove its obstruction vanishes.

Internal bottom_support_hit owns the actual prescribed Whitney line/corner class, C3 owns OPEN EqOn collars, and C4 owns smooth normal thickening. Those scopes were not written or duplicated. Remaining DAG: actual prescribed geometric boundary class and topological obstruction/extension compatibility → apply this true relative smoothing result with its legitimate continuous sigma input → smooth framed disk and required tubular injectivity/embeddedness → Whitney/DET and actual cancellation/basin/global scheduling obligations → SAME-W proper product → original topological Poincare theorem. No DET, full Whitney-framing, cancellation or full theorem claim is made.

TARGET_FREEZE.json, CHECKPOINT00–03.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json seal the exact packet. build/PACKET_CHECK.json verifies final metadata hashes and complete exclusive-scope coverage. All writes remain inside relative_smooth_nonzero_normal_section; all sealed prior bytes and failure history remain. No Git, new model, push, foreign/integration write or account/API/billing change occurred. Coordinator commit pending; commit_sha is null.
'''
(root/'REPORT.md').write_text(report)
taskpath=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks')/task/'TASK.md'
bindings=read(root/'environment/supplier_bindings.json')
p={'task':task,'scope':str(root),'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'root_contract_user_reported':'HEAD at exact task path; no Git used to resolve HEAD',
 'prior_host_commit_user_reported':'652317923ce0fdd9201edc5732c5ecd84c507668','theorems':theorems,
 'target_freeze':ref(root/'TARGET_FREEZE.json'),'checkpoints':[ref(root/f'CHECKPOINT{n}.json') for n in ['00','01','02','03']],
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
