#!/usr/bin/env python3
"""Bind actual bounded checkpoints without relabeling the exact old target proved."""
import datetime,hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent;worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
write=lambda p,d:p.write_text(json.dumps(d,indent=2)+'\n')
ref=lambda p:{'path':str(p),'sha256':sha(p)}
v=read(root/'build/verification.json');assert v['status']=='PASS' and v['full_nonempty_target_status']=='OPEN'
r=v['current_successful_receipts'];failures=[pathlib.Path(p) for p in v['failure_receipts']]
status='ACTUAL_SUPPORTED_FAMILY_WITH_WHOLE_ANNULUS_NATIVE_RANK_PROVED_EXACT_FULL_TARGET_OPEN'
write(root/'CHECKPOINT03.json',{'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'owned_receipts':r,'verification':ref(root/'build/verification.json'),'all_owned_std3_safety':'PASS','exact_old_full_target_status':'OPEN','remaining_DAG':v['remaining_DAG'],'commit_sha':None})
report=f'''# Actual native plumbing pasting — bounded proof checkpoint

The **EXACT old full proposition remains OPEN**. PlumbingPastingTarget is only
an alias of ActualGlobalPlumbingCompatibility.actualGlobalPlumbingCompatibilityTarget;
Target001 compiled and was frozen BEFORE proofs. exact_old_target_type proves
only this definitional type identity, not the proposition. No weaker target was
substituted, and no desired H/matching/interpolation-rank/pasting certificate was
added to an original raw consumer.

This packet genuinely proves the remaining off-center interpolation, actual
uniform convex-jet control, actual chart-image rooms, disjoint smooth source
cutoffs, actual smooth supported branch replacements, full native rank along
EVERY point of their zero sections including support annuli, and a raw d/S/P
producer of BOTH supported branch families in the SAME original P charts.
A generic finite disjoint assembly lemma is also proved. The final instantiation
of that lemma on translated actual pieces and the final uniform-room extraction
have not been completed within this bounded invocation.

Official Lean **4.35.0 Release** compiled all {v['owned_module_count']} owned modules.
The all-owned/private/generated gate passed **ALL{v['owned_declaration_count']} std3/safety**,
including {v['internal_detail_declaration_count']} internal/generated and
{v['private_declaration_count']} private declarations. Only propext, Classical.choice,
Quot.sound are accepted; axioms, sorryAx dependencies, unsafe, partial and
implementedBy declarations are rejected. This verifies the actual checkpoints,
not the still-open full raw target.

Root contract: user-reported `9f0a6a476b`. Sealed predecessor: task-reported
`6e165a47e8f4806c0a44410a06f55de61cb878b2` (import `6a1d8a816`), untouched.
No Git, new models, push, foreign writes, whole-library rebuild or new dependency
overlay was used. Coordinator commit is pending; no new SHA is claimed.

## Actual proof checkpoints

1. **Off-center full derivative.** interpolate_common_value_jet proves that
   f+a(g-f), wherever f=g, has full derivative (1-a)Df+aDg. The cutoff derivative
   term multiplies EXACT zero. actual_axis_convex_jet instantiates this on actual
   branchCoordinateMix at every original source-axis point in its chart room,
   including a nonconstant support annulus, not just the center.
2. **Uniform invertibility.** smooth_convex_derivative_room constructs a genuine
   C1 neighborhood, restricts the derivative to that open subtype, and consumes
   the NEW independent ConvexJetControl.uniform_convex_jet_room supplier on a
   compact singleton and every t in [0,1]. actual_branch_uniform_convex_room
   supplies its common invertible center jet from the actual native free-H jet
   and computed Lambda. No successful convex-rank hypothesis is supplied.
3. **Actual image and coordinate smoothness rooms.** Continuity constructs a
   joint source-normal polydisk on which every convex mixture stays in the
   SAME original convex chart-target polydisk. actual_joint_coordinate_room
   derives actual H source containment and joint smooth chart coordinates
   directly from native free-H smoothness in the physical halfspace target.
4. **Actual bumps and disjoint rooms.** sourceOnlyBump is globally smooth, takes
   values in [0,1], has an inner closed plateau, and has compact closed support
   strictly inside its actual chosen source room. actual_branch_rooms_pairwise
   uses BOTH original room disjointness fields, including the two branches of
   one double point. actual_source_bumps_pairwise gives all original branch
   labels pairwise disjoint CLOSED source supports.
5. **Genuine supported branch maps.** actual_supported_branch_piece shrinks
   the actual coordinate/image/convex/source rooms simultaneously. It builds
   the coordinate interpolation and consumes the NEW independent native
   chart-supported-pasting supplier to produce an ACTUAL X-valued smooth map.
   It retains the exact original zero section and exact inner Lambda plateau,
   agrees with the original free H outside a closed support, and bounds its
   source radius by the ORIGINAL room radius. An auxiliary normal bump is used
   for closed parameter support; it is identically one on the inner normal core,
   where the source-only cutoff is exactly the prescribed branchCoordinateMix.
   This extra cutoff is explicit and does not alter the original zero section.
6. **Whole-annulus NATIVE rank.** supported_piece_native_rank transports the
   actual uniformly invertible mixed coordinate jets through the SAME inverse
   chart. Outside support it uses a genuine old-H neighborhood germ. It proves
   native full rank on the ENTIRE original zero section, including every support
   annulus. Actual source translations retain the original product model and
   their full native identity derivative.
7. **Raw supported family.** actual_supported_family consumes the sealed
   actualPlumbingJetTarget_holds ONCE on original d/S/P, constructs BOTH actual
   supported branch maps in P.normal_form i's original chart (right chart
   explicitly swapped), and retains SAME J/free H, original center labels,
   actual positive radii, original zero equations, native ranks and inner
   plateaus. expanded_supported_family_consumer exposes the literal raw
   signature and BOTH whole-zero-section native rank conclusions. There is
   no successful H/matching/paste or rank-interpolation certificate input.
8. **Finite assembly lemma.** finiteDisjointPaste handles every finite index
   family, including empty. Finite disjoint open rooms and finite closed supports
   give real inside/outside neighborhood germs, native smoothness and zero-section
   native rank from individually proved pieces. actual_native_piece_smooth
   consumes the supplied native chart-pasting theorem, without duplicating its
   local-smoothness proof. The actual translated SupportedFamily has not yet
   been instantiated into this generic assembler.

## Receipts and preservation

- Exact old alias freeze: `{pathlib.Path(r['PlumbingPastingTarget']['receipt']).name}` / CP00.
- Actual off-center/convex/image/bump proofs: CP01 and their source-bound receipts.
- Actual supported branch construction: `{pathlib.Path(r['PlumbingPastingLocal']['receipt']).name}`.
- Whole zero-section native rank: `{pathlib.Path(r['PlumbingPastingNativeRank']['receipt']).name}`.
- Raw actual family: `{pathlib.Path(r['PlumbingPastingFamily']['receipt']).name}` / CP02.
- Expanded actual raw consumer: `{pathlib.Path(r['PlumbingPastingConsumers']['receipt']).name}`.
- ALL{v['owned_declaration_count']} gate: `{pathlib.Path(r['AuditPlumbingPasting']['receipt']).name}` / CP03.
- build/verification.json checks all {v['compiler_attempts_checked']} attempts, source/log/snapshot/object
  hashes, official435 binary/version, frozen chronology and exact consumer coverage.
- environment/supplier_bindings.json pins {v['supplier_count']} named source/selected objects,
  all with genuine source-matching successful receipts. The initially absent
  NEW suppliers became available and were actually consumed; no supplier input
  is currently alleged missing. The old environment bytes before extending
  LEAN_PATH are preserved for all earlier receipts.
- ARTIFACTS.json, PROVENANCE.json, HANDOFF_FINAL.json and build/PACKET_CHECK.json
  bind the exact current delivery and its explicit FULL-target OPEN status.

All {len(failures)} failed compiler receipts/logs/source snapshots remain:
'''
for p in failures:report+='- build/'+p.name+'\n'
report+='''
These failures concern actual composition elaboration, preimage notation,
section-variable inclusion, product native source jets and explicit type casts.
They were fixed and current sources recompiled. Prior successful source versions
also remain in immutable snapshots. No failed placeholder is part of the accepted
current proof; the recursive all-owned gate checks every current declaration.

## Exact remaining proof DAG

1. Translate the ACTUALLY produced supported branch maps back from their relative
   source coordinates to one original (z,w) parameter space. Their radius bounds
   already retain containment in the original pairwise disjoint source rooms.
2. Instantiate finiteDisjointPaste on that actual family; retain both exact inner
   plumbing plateaus, all original center labels, whole original zero section,
   and native zero-section rank in one final map H.
3. Take finite positive minima for the inner source/normal rooms and center
   source-interior rooms. Apply the already available native rank-openness/
   compactness supplier to get ONE source neighborhood and uniform positive
   normal radius. Construct the EXACT old CompatiblePlumbingData, keeping the
   explicit Lambda_right inverse composed with swap composed with Lambda_left.
4. Only after that, prove the frozen exact full raw proposition and expose its
   expanded ORIGINAL A/D-only consumer via the SAME-rich producer. Neither full
   raw proof nor original A/D consumer is claimed in this checkpoint.

No zero framing, global H injectivity, embedded/framed disk/DET, Whitney move,
geometric cancellation, proper assembly/product or original theorem is claimed.
The remaining work is an actual construction/proof leaf; no external missing
supplier, hypothetical success wrapper or authentication/quota failure is alleged.
'''
(root/'REPORT.md').write_text(report)
checks=[root/('CHECKPOINT0'+str(i)+'.json') for i in range(4)]
base={'task':'CX-CODEX1-ACTUAL-GLOBAL-PLUMBING-PASTING','contract_user_reported':'9f0a6a476b','status':status,'commit_sha':None,'no_git_used':True,'coordinator_commit_pending':True,'target_freeze':ref(root/'TARGET_FREEZE.json'),'verification':ref(root/'build/verification.json'),'report':ref(root/'REPORT.md'),'checkpoints':[ref(p) for p in checks],'owned_receipts':r,'owned_sources':[ref(p) for p in sorted((root/'source').glob('*.lean'))],'named_original_apis':[s['source'] for s in read(root/'environment/supplier_bindings.json')['suppliers']],'supplier_bindings':ref(root/'environment/supplier_bindings.json'),'failed_compiler_receipts':[ref(p) for p in failures],'metadata_failure_receipts':[ref(pathlib.Path(p)) for p in v['metadata_failure_receipts']],'remaining_gap_for_frozen_target':v['remaining_gap_for_frozen_target'],'temporary_core_hypotheses':[],'full_nonempty_target_status':'OPEN','remaining_DAG':v['remaining_DAG'],'actual_raw_checkpoint_supplier':'Poincare4D.ActualGlobalPlumbingPasting.actual_supported_family','expanded_supplier':'Poincare4D.ActualGlobalPlumbingPasting.expanded_supported_family_consumer','full_target_supplier':None}
write(root/'PROVENANCE.json',base);write(root/'HANDOFF_FINAL.json',dict(base,provenance=ref(root/'PROVENANCE.json')))
excluded={root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'}
files=sorted(p for p in root.rglob('*') if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts)
write(root/'ARTIFACTS.json',{'scope':str(root),'commit_sha':None,'no_git_used':True,'status':status,'files':[{'path':str(p.relative_to(worktree)),'sha256':sha(p)} for p in files],'commit_paths':sorted(str(p.relative_to(worktree)) for p in files+list(excluded)),'objects_not_requested_for_commit':[ref(p) for p in sorted((root/'objects').glob('*.olean'))]})
print('Recorded actual bounded checkpoint with exact FULL target OPEN:',len(files),'files')
