#!/usr/bin/env python3
"""Record actual prescribed-band proof, exact evidence and remaining DAG."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ref=lambda p:{'path':str(p),'sha256':sha(p)}
read=lambda p:json.loads(p.read_text())
write=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=read(root/'build/verification.json');assert v['status']=='PASS'
r=v['current_successful_receipts'];audit=r['AuditPrescribedBand']['receipt']
task='CX-CODEX1-ACTUAL-PRESCRIBED-REGULAR-BAND'
status=f"TRUE_ACTUAL_PRESCRIBED_REGULAR_BAND_FIELD_FLOW_ANCHORS_AND_RATE_PLACEMENT_PROVED; ALL{v['owned_declaration_count']}_STD3_SAFETY_PASS"
freeze=read(root/'TARGET_FREEZE.json')
freeze.setdefault('original_pre_proof_freeze_status',freeze['status'])
freeze.update(status=status,remaining_gap_for_frozen_targets=None,temporary_core_hypotheses=[],all_owned_gate_receipt=audit)
write(root/'TARGET_FREEZE.json',freeze)
for n in ['00','01']:
 p=root/f'CHECKPOINT{n}.json';d=read(p);d.setdefault('original_author_checkpoint_status',d['status'])
 d.update(final_status=status,all_owned_gate_receipt=audit,remaining_gap_for_checkpoint=None);write(p,d)
cp2=read(root/'CHECKPOINT02.json')
cp2.update({'status':'ACTUAL_COMPLETE_BAND_FLOW_TRANSPORT_ANCHORS_AND_RATE_PLACEMENT_PROVED',
 'receipt':r['PrescribedBandMain']['receipt'],'receipt_sha256':r['PrescribedBandMain']['receipt_sha256'],
 'theorem':'Poincare4D.PrescribedBandMain.actualPrescribedRegularBandTarget_holds',
 'claims':['Actual complete globally jointly smooth SAME-W flow of the constructed field',
 'Same physical ends preserved and same original pointwise slab rate used',
 'Actual transport family of diffeomorphisms on all canonical full band levels',
 'Actual midpoint reference level, original anchors and exact two-way flow equations',
 'RatePlacement produced from raw original Xi data, not assumed'],
 'remaining_gap_for_checkpoint':None,'commit_sha':None})
write(root/'CHECKPOINT02.json',cp2)
write(root/'CHECKPOINT03.json',{'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'exact_consumer_receipt':r['PrescribedBandConsumers'],'all_owned_gate_receipt':r['AuditPrescribedBand'],
 'verification':ref(root/'build/verification.json'),'remaining_gap_for_frozen_targets':None,
 'temporary_core_hypotheses':[],'commit_sha':None})
theorems={
 'finite_normalized_local_patch':'Poincare4D.PrescribedBandPatch.exists_normalized_patch',
 'actual_old_slab_field':'Poincare4D.PrescribedBandField.exists_base',
 'actual_prescribed_field':'Poincare4D.PrescribedBandField.actualPrescribedBandFieldTarget_holds',
 'actual_complete_same_field_flow':'Poincare4D.PrescribedBandMain.complete_of_slab',
 'actual_terminal':'Poincare4D.PrescribedBandMain.actualPrescribedRegularBandTarget_holds',
 'exact_raw_field_consumer':'Poincare4D.PrescribedBandConsumers.exact_raw_field_target',
 'exact_raw_transport_consumer':'Poincare4D.PrescribedBandConsumers.exact_raw_transport_target',
 'expanded_original_consumer':'Poincare4D.PrescribedBandConsumers.expanded_original_prescribed_band_consumer'}
gap={'status':'OPEN','not_a_hidden_success_input':True,
 'closed_by_this_packet':'Compatible NORMALIZED original-field band placement and actual common-level anchors are produced from raw original Xi and regular-band room data. No chosen desirable B or RatePlacement is input.',
 'first_missing_leaf':'A genuine continuous path between the produced anchors x0,x1 inside the correct SAME regular INTERIOR level g=c.',
 'further_leaves':['Full ORIGINAL model BALL retention and whole original V0 gluing',
 'Protected families/basins and actual selected-pair cancellation',
 'Proper global scheduling and index normalization','Whitney framing/DET/M3',
 'SAME-W proper global product and original topological Poincare theorem'],
 'why_not_closed':'Flow anchors in the same regular level need not lie in the same level component. No such connectivity follows here from whole-W contractibility. Open field germs do not by themselves supply entire model balls or cancellation.'}
rows='\n'.join(f"| {m} | [build/{pathlib.Path(d['receipt']).name}](build/{pathlib.Path(d['receipt']).name}) | 0 |" for m,d in r.items())
failed='\n'.join(f"- [build/{pathlib.Path(p).name}](build/{pathlib.Path(p).name})" for p in v['failure_receipts'])
report=f'''# Actual prescribed regular-band field and transport — proved

{status}. Both exact pre-proof frozen raw targets are proved, with no temporary Core success hypothesis and no remaining proof gap for this packet. Root contract 50661b92d9c203f18a4da75b3f2ac60af5aae2e6 and predecessor host commit e1b16f328f5969e8a1902560ab702d50397bbb7d are user-reported; no Git inspection or new commit was performed.

## Raw original inputs and exact output

Retain the SAME OriginalMorseData, literal W=CappedCylinder U, original g and genuine three-stratum RegularBand on [lo,hi], with lo<hi. Raw input consists of two actual marked points y0,y1, their actual g-levels a,b, disjoint OPEN rooms O0,O1 containing them in the native INTERIOR and strict band, and two original globally smooth native tangent fields Xi with actual positive modelSpeed=-dgXi on Oi. No band field B, desired normalized-field placement, flow alignment, common-level path, successful connector, or RatePlacement is an input. There is no Boundaryless W assumption. OriginalRooms is only a record of those expanded raw local hypotheses; the expanded consumer states each one separately.

The output is an actual compact smooth whole-band field, with dg=-1 at EVERY point of the entire closed band, the original global rate bounds [-1,0], native physical-end tangency, and exact equality to (-dgXi)^(-1) times Xi on produced full OPEN Hi containing yi and lying in Oi. The old and new slab fields, actual compact patch set K inside O0 union O1, literal equality outside K, and an OPEN neighborhood of BOTH physical ends where they agree are retained in PrescribedField.

The SAME actual new field is completed to a genuine SmoothRegularFlow: complete all-real native integral curves, group law, arbitrary-time joint C-infinity, compact support stationarity and exact bottom/top preservation. A true SmoothTransportFamily is then constructed from this flow, with the existing canonical actual full-level atlases, actual smooth inverse level maps, cocycle and self laws. The construction does not promote an arbitrary old topological collar to smoothness.

Choose the actual midpoint c=(lo+hi)/2 inside the band and construct x0=B.flow y0(a-c), x1=B.flow y1(b-c). The original slab-rate theorem proves g(xi)=c. The actual group law proves B.flow x0(c-a)=y0 and B.flow x1(c-b)=y1. Positivity of the original model speeds and the exact normalized equalities give the literal Xi=modelSpeedXi times B.field on Hi. Thus the exact existing variable-rate RatePlacement is an OUTPUT from raw original fields. No prescribed clock, germ connector or retiming infrastructure was duplicated.

## Source-faithful construction

First call exists_actual_native_regular_slab_field on the original g and its literal physical bottom/top restrictions. Original data supplies actual smoothness and compact sublevels; the genuine RegularBand supplies native and both physical-stratum noncriticality. This producer exports actual smoothness, compactness, pointwise dg=-1, global rate bounds and boundary tangency. The proof retains these exports as SlabField. In particular, it never infers an unexported derivative from an abstract B.value property.

At each yi, use the actual finite native compact cutoff producer to get nested compact buffers C inside interior B inside Oi, with yi in interior C. Choose q=1 on B with compact support in Oi, then p=1 on C with compact support inside interior B. For r=-dgXi, set

```text
d(x) = q(x) r(x) + (1-q(x)),
Z(x) = d(x)^(-1) Xi(x).
```

The actual smooth rate r comes from the tangent map of original g applied to the original smooth Xi. Where q is nonzero, its support lies in Oi and r>0; elsewhere d=1. The convex scalar argument proves d>0 EVERYWHERE. Therefore Z is a globally smooth extension, with no singular reciprocal. On the whole support of p, q=1, hence Z=r^(-1) Xi and its exact g-rate is -1. This finite producer needs no new global partition hypothesis.

For the two disjoint rooms, take the actual mixture

```text
Y = p0 Z0 + p1 Z1 + (1-p0-p1) Vold.
```

Disjointness makes the opposite cutoff zero whenever one is active. Every active patch is inside the strict original band, where both its normalized rate and the exported old rate equal -1. Direct linearity then proves the STRONGER identity dgY(x)=dgVold(x) for EVERY x of W. Thus the original whole-band rate and global bounds survive exactly. The actual support of Y is contained in the compact union of the two cutoff supports and the old field support. Outside the compact patch K it equals Vold. Since K lies in native-interior rooms, its open complement contains both genuine physical ends; old tangency is unchanged there. Native scalar arithmetic uses the genuine NormedSpace.fromTangentSpace identification explicitly.

Finally invoke exists_capped_complete_solution_family on THIS actual Y with its proved smoothness, compactness and native end tangency. Apply exists_smooth_native_complete_family to the same family. native_integralCurve_slab_rate consumes the EXPORTED pointwise rate and bounds, yielding the true original-g value law. transportFamilyOfFlow retains the identical field and flow while producing the actual simultaneous full-level diffeomorphisms. All anchor and RatePlacement equations follow from these actual outputs.

## Official435 compilation, exact consumers and all-owned gate

The raw target compiled successfully as PrescribedBandTarget-003 and was frozen BEFORE any owned proof source/build. Target001/002 were genuine failed elaboration attempts and remain preserved; they were not relabeled success. The frozen source bytes did not change during proof work. Both exact raw field/transport consumers and the expanded original-input consumer compile. The latter exposes whole-band derivative, actual compactness, complete native integral curves, joint smoothness and physical-end preservation together with the actual anchors and produced RatePlacement.

| Module | Current source-bound receipt | Exit |
|---|---|---|
{rows}

Compiler: {v['official_compiler']['version_output']}. Every author build enforces autoImplicit=false, finite heartbeats and a 240-second bound. The actual all-owned AuditPrescribedBand checks EVERY {v['owned_declaration_count']} declaration in all {v['owned_module_count']} owned modules, including {v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated declarations (overlap), with nonempty coverage in every module. Transitive axioms are restricted to propext/Classical.choice/Quot.sound. Owned axioms, unsafe/partial declarations and implementedBy overrides are rejected. Exact consumer names are covered by the actual gate. No unchanged path-smoothing or other dependency module was rebuilt or recounted.

[build/verification.json](build/verification.json) checks all {v['compiler_attempts_checked']} actual compiler attempts, exact source snapshots/log/environment hashes, current source/object bindings, target-before-proof chronology, all audit counts and named consumers. It also checks {v['supplier_binding_verification']['supplier_count']} selected named supplier source/object bindings; {v['supplier_binding_verification']['source_receipt_bound_count']} have actual source/selected-object matching success receipts. The three inherited binding limits remain explicit for CappedNativeCompleteness, NativeConstrainedFieldGluing and NativeFlowUniqueness. Legacy missing historical object/log/snapshot hashes are not fabricated; current checks are labeled as current. Standard transitive axiom checks pass for what is actually used. This is not an independent semantic review or full dependency-source rebuild.

All {len(v['failure_receipts'])} failed compiler attempts and their exact source snapshots and logs remain:

{failed}

The failed target attempts caught the native tangent scalar order elaboration and the actual tangency namespace. The local-patch attempts caught record layout and the distinction between tagged native real tangents and actual scalar values. Field001 corrected explicit real-linear evaluation and support membership elaboration. Main001 corrected a set-membership annotation in the anchor height proof. These failures remain historical; current successful declarations have no proof hole or nonstandard axiom. Any provisional sorryAx error-recovery output belongs only to archived failed attempts. Current harmless unused-binder/section-variable lints are not proof gaps. Any metadata failures, if present, are separately enumerated in PROVENANCE and verified as non-compiler failures.

## Exact honest remaining DAG

The normalized original-field placement leaf is now CLOSED from raw original fields and interior regular-band rooms; actual common-level anchors and RatePlacement are produced. The first missing application input is a genuine continuous path between THESE anchors in the correct SAME regular INTERIOR level g=c. Being in the same level does not prove being in the same level component, and whole-W contractibility supplies no such assertion here.

Next DAG: selected-pair continuous interior-level path between the produced anchors → consume the existing smoothing/connector/variable-rate retiming packets → retain full ORIGINAL model BALLS and whole original V0 gluing → protected families/basins and actual selected-pair cancellation → proper global scheduling and index normalization → Whitney framing/DET/M3 → SAME-W proper global product → original topological Poincare theorem. No all-pair selection, full original model-ball producer, cancellation or full theorem is claimed.

## Handoff

TARGET_FREEZE.json, CHECKPOINT00–03.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json bind all sources and evidence. build/PACKET_CHECK.json verifies final metadata and full scope coverage. All writes are confined to actual_prescribed_regular_band. Sealed predecessor bytes and all failures are preserved. No Git, new model, push, foreign/integration write or account/API/billing change occurred. Coordinator commit pending; commit_sha is null.
'''
(root/'REPORT.md').write_text(report)
taskpath=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks')/task/'TASK.md'
bindings=read(root/'environment/supplier_bindings.json')
p={'task':task,'scope':str(root),'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'root_contract_user_reported':'50661b92d9c203f18a4da75b3f2ac60af5aae2e6',
 'prior_host_commit_user_reported':'e1b16f328f5969e8a1902560ab702d50397bbb7d','theorems':theorems,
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
 'commit_policy':'No Git; coordinator commits; authorized consecutive checkpoints completed without ordinary review wait.',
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
