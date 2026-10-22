#!/usr/bin/env python3
"""Seal the actual whole-compact placement proof and exact remaining DAG."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ref=lambda p:{'path':str(p),'sha256':sha(p)}
read=lambda p:json.loads(p.read_text())
write=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=read(root/'build/verification.json');assert v['status']=='PASS'
r=v['current_successful_receipts'];audit=r['AuditCompactBand']['receipt']
task='CX-CODEX1-COMPACT-PRESCRIBED-REGULAR-BAND'
status=f"TRUE_WHOLE_COMPACT_PRESCRIBED_REGULAR_BAND_FIELD_AND_TRANSPORT_PROVED; ALL{v['owned_declaration_count']}_STD3_SAFETY_PASS"
freeze=read(root/'TARGET_FREEZE.json')
freeze.setdefault('original_pre_proof_freeze_status',freeze['status'])
freeze.update(status=status,remaining_gap_for_frozen_targets=None,temporary_core_hypotheses=[],all_owned_gate_receipt=audit)
write(root/'TARGET_FREEZE.json',freeze)
for n in ['00','01','02']:
 p=root/f'CHECKPOINT{n}.json';d=read(p);d.setdefault('original_author_checkpoint_status',d['status'])
 d.update(final_status=status,all_owned_gate_receipt=audit,remaining_gap_for_checkpoint=None);write(p,d)
write(root/'CHECKPOINT03.json',{'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'exact_whole_compact_and_empty_consumer_receipt':r['CompactBandConsumers'],
 'all_owned_gate_receipt':r['AuditCompactBand'],'verification':ref(root/'build/verification.json'),
 'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],'commit_sha':None})
theorems={
 'whole_compact_normalized_patch':'Poincare4D.CompactBandPatch.exists_normalized_patch',
 'reusable_two_compact_autonomous_assembly':'Poincare4D.CompactBandField.assemble',
 'exact_field_target':'Poincare4D.CompactBandField.compactPrescribedBandFieldTarget_holds',
 'exact_transport_target':'Poincare4D.CompactBandMain.compactPrescribedRegularBandTarget_holds',
 'raw_field_consumer':'Poincare4D.CompactBandConsumers.exact_raw_field_target',
 'raw_transport_consumer':'Poincare4D.CompactBandConsumers.exact_raw_transport_target',
 'expanded_whole_compact_consumer':'Poincare4D.CompactBandConsumers.expanded_original_whole_compact_consumer',
 'empty_case_consumer':'Poincare4D.CompactBandConsumers.empty_rooms_and_compacts_consumer'}
gap={'status':'OPEN','not_a_hidden_success_input':True,
 'closed_by_this_packet':'Generic compact autonomous regular-band placement on OPEN neighborhoods of ENTIRE arbitrary K0 and K1, including empty sets; complete SAME-W original smooth transport.',
 'immediate_consumer_owner':'Claude W11 supplies actual original model radial fields, entire same-chart compact radial tube/swept-family compactness and room membership, and explicit radial flow/ODE.',
 'first_missing_application_inputs':['Actual model/tube compactness and membership in the stated positive-speed interior band rooms for the intended W11 application.',
 'For a selected critical-pair connector: a genuine continuous path in the correct SAME regular INTERIOR level component.'],
 'further_leaves':['Full original model-ball retention and whole original V0 gluing',
 'Protected families/basins and actual selected-pair cancellation',
 'Proper global scheduling and index normalization','Whitney framing/DET/M3',
 'SAME-W proper global product and original topological Poincare theorem'],
 'critical_center_boundary':'A model ball containing a critical center with modelSpeed=0 is NOT an admissible Ki under these raw positive-speed room hypotheses.',
 'separate_scope':'This theorem constructs an autonomous band field. It does not implement the separate time-dependent relative_spatial_family_patch record/equation.'}
rows='\n'.join(f"| {m} | [build/{pathlib.Path(d['receipt']).name}](build/{pathlib.Path(d['receipt']).name}) | 0 |" for m,d in r.items())
failed='\n'.join(f"- [build/{pathlib.Path(p).name}](build/{pathlib.Path(p).name})" for p in v['failure_receipts']) or 'None.'
metafailed='\n'.join(f"- [build/{pathlib.Path(p).name}](build/{pathlib.Path(p).name})" for p in v['metadata_failure_receipts']) or 'None.'
report=f'''# Whole-compact prescribed regular-band field and transport — proved

{status}. Both exact frozen raw targets are proved with no temporary Core success hypothesis and no proof gap for this packet. The current root contract is the user-specified HEAD task, bound below to its actual TASK.md hash without using Git. Predecessor actual_prescribed_regular_band host commit 8bceeee41ef71e23c1e54c06449f9f039fa9df9b is user-reported. No current commit SHA is claimed.

## Exact original inputs and whole-compact output

Retain SAME OriginalMorseData, literal native W=CappedCylinder U, original g and genuine three-stratum RegularBand on [lo,hi], with lo<hi. Original globally smooth native fields X0,X1 have actual positive modelSpeed=-dgXi on disjoint OPEN rooms O0,O1 contained in the native INTERIOR and strict original band. The raw sets K0,K1 are ANY actual compact subsets of those rooms. Either or both compact sets and either or both rooms may be EMPTY. There is no nonemptiness premise, marked-point witness, chosen cutoff, bump, plateau, matching certificate, successful placement or desired flow input. No Boundaryless W assumption is introduced.

Produce OPEN H0,H1 with ENTIRE Ki contained in Hi contained in Oi, and an actual compact globally smooth whole-band field Y with Y(x)=(-dgXi(x))^(-1) times Xi(x) for EVERY x in Hi. Matching is on open neighborhoods of the entire compact sets, not a neighborhood of one chosen point and not merely pointwise on Ki. The output retains the old and new EXISTING SlabField records, global exact derivative identity dgY=dgVold at every x, whole closed-band dgY=-1, global rate bounds [-1,0], native end tangency and compact support.

The actual compact patch set lies inside O0 union O1. Y equals the internally produced old field outside that compact set and on an OPEN neighborhood of both ACTUAL physical ends. Complete the identical Y using the already proved complete_of_slab, and construct its actual SmoothTransportFamily with transportFamilyOfFlow. The produced SmoothRegularFlow has all-real native integral curves, literal group law, arbitrary-time joint C-infinity, compact-support stationarity, original-g band value law and physical bottom/top preservation. The transport family retains the identical actual field and flow and genuine smooth maps/inverses on the canonical original full-level atlases, with cocycle and self laws.

## Actual finite compact construction and reuse

The old point-only normalized-patch theorem cannot establish whole-compact matching and is not used to assert it. Its true formula is generalized to CompactNormalizedPatch. Reuse the existing exists_compact_buffer and finite exists_compact_cutoff on actual arbitrary compact K; do not replace K by a point. The cutoff supplier's source explicitly takes a finite subcover by genuine native smooth bump rooms and forms 1 minus the finite product of (1-bump_i), proving smoothness, bounds [0,1], compact support inside O, and value 1 on the supplied compact. The empty finite product is handled by that same proof, with no nonempty hypothesis.

Apply the existing buffer twice to get compact C,B with K contained in interior C, C contained in interior B and B contained in O. Choose q=1 on B with compact support in O, and p=1 on C with compact support in interior B. H=interior C is a genuine OPEN plateau around EVERY point of K. No openness of the level set p=1 is assumed.

For the actual smooth scalar r=-dgXi, use the exact earlier nonsingular formula

```text
d(x) = q(x) r(x) + (1-q(x)),
Z(x) = d(x)^(-1) Xi(x).
```

Where q is nonzero, x belongs to O and r>0; elsewhere d=1. Thus d is globally smooth and positive. Z is a genuine globally smooth extension. On the whole support of p, q=1, so Z=r^(-1) Xi and its actual native rate is -1. This generalization needs no selected point in K. For K empty, all buffer and finite-cover operations remain valid.

Export a reusable assemble theorem taking any existing actual SlabField and the two internally produced compact patches. It forms the actual autonomous field

```text
Y = p0 Z0 + p1 Z1 + (1-p0-p1) Vold.
```

Disjoint O0,O1 make the opposite cutoff vanish wherever one is active. Every active patch lies in the strict original regular band, where both the normalized patch rate and the exported old field rate equal -1. Exact real-linear evaluation proves dgY(x)=dgVold(x) for ALL x, not merely an inequality on K. Thus all original global bounds and whole-band rate are retained. The support proof uses the compact union of the two cutoff supports and old field support. The patch itself is the union of the two compact cutoff supports; its open complement contains both physical ends by actual native interiority. Literal equality there transfers the original native end tangency.

The exact raw field terminal PRODUCES the old SlabField via PrescribedBandField.exists_base and both compact patches internally, then invokes assemble. Neither patch is a raw desired-success input. SlabField and the old regular-slab producer are reused unchanged. The full transport terminal is a short consumption of the actual new field by the already proved complete_of_slab and transportFamilyOfFlow. No compact completeness, scalar clock, germ connector, point-anchor construction, or path-smoothing infrastructure is duplicated. The separate time-dependent relative_spatial_family_patch is not this autonomous theorem.

## Exact raw, expanded and empty consumers

Both exact raw targets have direct consumers. The expanded_original_whole_compact_consumer states every original hypothesis separately and exposes open neighborhoods of ENTIRE Ki, actual normalized-field equalities there, Xi=modelSpeedXi times the new field on all Ki, whole-band rate, compact support, complete native integral-curve laws, joint smoothness and physical-end preservation. It takes no matching/flow certificate and does not weaken Ki to finitely many representative points.

empty_rooms_and_compacts_consumer starts only from actual original Morse data and the genuine regular band. It chooses both rooms and compact sets empty, uses genuinely smooth zero original fields and proves all empty room hypotheses without any selected point or nonempty premise. It produces the actual smooth transport and proves its field equals BOTH the new and old field EVERYWHERE: an empty patch must be empty. Mixed empty/nonempty compacts are already covered by the universal raw theorem and the same construction.

The frozen CompactBandTarget-001 compiled exit0 before owned mathematical proof work. Its bytes are unchanged. The target freeze predates all owned proof builds. No pre-existing point-only result was relabeled as whole-compact matching.

## Official435 source-bound verification

| Module | Current source-bound receipt | Exit |
|---|---|---|
{rows}

Compiler: {v['official_compiler']['version_output']}. All author builds enforce autoImplicit=false, finite heartbeats and a 240-second bound. The actual all-owned gate checks EVERY {v['owned_declaration_count']} declaration in all {v['owned_module_count']} modules, including {v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated declarations (overlap), with nonempty coverage in each module. Transitive axioms are restricted to propext/Classical.choice/Quot.sound. Owned axioms, unsafe/partial declarations and implementedBy overrides are rejected. Both exact raw consumers, the expanded whole-compact consumer and the genuine empty-case consumer are included by module ownership.

[build/verification.json](build/verification.json) verifies all {v['compiler_attempts_checked']} compiler attempts, immutable source snapshots/log/environment hashes, current source/object bindings, frozen-target chronology, exact consumer names and all-owned audit coverage. It verifies {v['supplier_binding_verification']['supplier_count']} selected named original supplier bindings, of which {v['supplier_binding_verification']['source_receipt_bound_count']} have source/selected-object matching actual success receipts. Three inherited binding limits remain explicit for CappedNativeCompleteness, NativeConstrainedFieldGluing and NativeFlowUniqueness. Legacy missing historical object/log/snapshot hashes are not invented; current hashes remain labeled current. This is not an independent semantic review or full dependency-source rebuild. No unchanged supplier, path-smoothing module or whole dependency bank was rebuilt or recounted; no new namespace overlay was created.

All failed compiler attempts and snapshots/logs are preserved:

{failed}

Metadata failures, separately preserved and never presented as compiler receipts:

{metafailed}

Current successful declarations have no proof hole or nonstandard axiom. Harmless unused-binder/section-variable lints do not weaken the result. Any provisional error-recovery output in a failed attempt is confined to its archived log.

## Honest application boundary and remaining DAG

Generic compact autonomous regular-band placement is CLOSED. Claude W11 remains responsible for the actual original model radial field, the actual entire same-chart radial tube/swept compact sets, their compactness and membership in the positive-speed native interior band rooms, and explicit radial flow/ODE. This packet does not assert those application hypotheses or take over that task. It supplies the genuine field producer once those raw geometric data are available.

A model ball containing a critical center where modelSpeed=0 is NOT admissible as Ki under these strict positive-speed room hypotheses. This is not full original model-ball retention, whole original V0 gluing, a basin producer, selected-pair reachability, all-pair selection or cancellation. Original level connectivity is also separate: belonging to the same regular level does not establish belonging to the same level component, and whole-W contractibility supplies no such conclusion here.

Remaining DAG: actual W11 radial-field/tube data and a selected-pair path in the correct regular interior level as needed → existing protected connector/retiming chain and full ORIGINAL model-ball/whole-V0 retention → protected families/basins → actual selected-pair cancellation → proper global scheduling/index normalization → Whitney framing/DET/M3 → SAME-W proper global product → original topological Poincare. No full theorem claim is made.

## Handoff

TARGET_FREEZE.json, CHECKPOINT00–03.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json bind sources and evidence. build/PACKET_CHECK.json checks final hashes and complete exclusive-scope coverage. All writes stay inside compact_prescribed_regular_band. All sealed predecessor bytes and all failures are preserved. No Git, new model, push, foreign/integration write, account/API/billing change occurred. Coordinator commit pending; commit_sha remains null.
'''
(root/'REPORT.md').write_text(report)
taskpath=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks')/task/'TASK.md'
bindings=read(root/'environment/supplier_bindings.json')
p={'task':task,'scope':str(root),'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'root_contract_user_reported':'HEAD at exact task path; no Git used to resolve HEAD',
 'prior_host_commit_user_reported':'8bceeee41ef71e23c1e54c06449f9f039fa9df9b','theorems':theorems,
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
