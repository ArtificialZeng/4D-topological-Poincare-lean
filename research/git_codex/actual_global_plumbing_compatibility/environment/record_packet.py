#!/usr/bin/env python3
"""Record real partial mathematical checkpoints; never relabel full target proved."""
import datetime,hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent;worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
write=lambda p,d:p.write_text(json.dumps(d,indent=2)+'\n')
ref=lambda p:{'path':str(p),'sha256':sha(p)}
v=read(root/'build/verification.json');assert v['status']=='PASS' and v['full_nonempty_target_status']=='OPEN'
r=v['current_successful_receipts'];failures=[pathlib.Path(p) for p in v['failure_receipts']]
status='CP1_RAW_PROVED_CP2_CENTER_LEAF_PROVED_FULL_NONEMPTY_GLOBAL_TARGET_OPEN'
cp={'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'owned_receipts':r,'verification':ref(root/'build/verification.json'),'all_owned_std3_safety':'PASS','full_empty_packet_status':'PROVED','full_nonempty_target_status':'OPEN','remaining_gap_for_CP1':None,'remaining_gap_for_frozen_target':v['remaining_gap_for_frozen_target'],'remaining_DAG':v['remaining_DAG'],'commit_sha':None,'no_git_used':True}
write(root/'CHECKPOINT03.json',cp)
report=f'''# Actual native plumbing compatibility — proved jet checkpoint; full target OPEN

The actual raw-data **CP1 jet-matching producer is proved**, together with the
actual CP2 coordinate-interpolation center-jet/zero-section/plateau leaves and
the **full result for empty P**. The assigned full nonempty-family global
compatibility target remains **OPEN**. No theorem claiming that full result
has been declared, and no desired global matching/pasting success premise has
been added to a raw consumer.

Official Lean **4.35.0 Release** compiled all {v['owned_module_count']} owned modules.
The all-owned/private/generated std3/safety gate passed **ALL{v['owned_declaration_count']}**,
including {v['internal_detail_declaration_count']} internal/generated and
{v['private_declaration_count']} private declarations. It accepts only propext,
Classical.choice, Quot.sound and rejects axioms, sorryAx dependencies, unsafe,
partial and implementedBy declarations. This audit is a kernel/safety result
for these actual checkpoints; it is not a proof of the separately frozen full target.

Root contract is user-reported `88ed64841`; predecessor is task-reported host
`4306190d0`, preserved read-only. No Git, models, push, foreign writes, supplier
reimplementation, dependency rebuild or new dependency overlay was used.
Current commit SHA is absent: the coordinator commits this packet.

## Frozen targets and exact inputs

GlobalPlumbingTarget-002 was compiled and frozen BEFORE proof sources/builds.
It freezes TWO DISTINCT Props: actualPlumbingJetTarget (CP1) and
actualGlobalPlumbingCompatibilityTarget (the assigned FULL result).
TARGET_FREEZE.json retains the source hash, successful receipt and chronology.
Target001's actual binder syntax failure is preserved.

Both Props take only original smooth d, compact contractible source S, native
rank/interiority, the actual finite isolated double-point packet P, and its
actual source-center interior condition. There is no Boundaryless X assumption,
no raw H/freeframe/GL matrix/local desired match/protected injection success
premise. Physical target boundary and actual target interiority are retained.

The full frozen CompatiblePlumbingData requires a single final jointly smooth
immersed H with original zero section, positive uniform source/normal rooms,
exact agreement with BOTH original P-chart branches on their smaller rooms,
whole-S finite layout via the same finite rooms, and the explicit transition.
That nonempty-family record is NOT yet produced.

## CP1: actual producer, not arbitrary matrices as input

GlobalPlumbingMain.actualPlumbingJetTarget_holds internally consumes C4's
actualImmersedNormalThickeningFinal ONCE to obtain the global free H, open
source room, positive uniform normal radius, genuine smooth native quotient
frame, and invertible full native jet. It also consumes CD's actual
finitePlumbingRoomsTarget_holds for the SAME P charts/rooms, disjoint source
families, compact disjoint target rooms and whole-S preimage identity.

For every representative it constructs BOTH branch maps from P.normal_form i.
At the left center let D be the native derivative of the ORIGINAL chart and
L the actual full native derivative of free H. The coordinate jet is
M = D composed with L. The exact original-axis derivative gives
M(u,0)=(u,0). The actual computed blocks are
A(w)=first(M(0,w)) and B(w)=second(M(0,w)).
triangular_of_axis_fixing proves B bijective from the invertibility of this
actual M (whose free native L comes from the genuine quotient frame).
It constructs the real continuous-linear equivalence Lambda=M with
Lambda(u,w)=(u+A(w),B(w)). No arbitrary desired matrices are supplied.

The right branch uses swappedChart of the SAME original P chart to put its
original right source axis first. The original d and its x/y parameterizations
are never swapped or reselected. actual_branch_jet constructs positive actual
source/normal rooms, joint smoothness of the literal sheared inverse chart,
the exact original zero-axis law, center equality with free H and SAME FULL
native derivative. branch_chart_jet, branch_vertical_blocks and
both_actual_chart_jets expose the computed coordinate jets natively, with
explicit equal-basepoint tangent transport in BranchJet.native_full_jet.

The transition is literally Lambda_right inverse composed with swap composed
with Lambda_left. actual_local_transition proves the two original inverse-chart
maps obey this conjugated transition. No determinant sign, framing zero,
literal unsheared compatibility or global H matching is asserted.

## CP2: actual interpolation leaves proved

GlobalPlumbingMix defines the genuine chart-coordinate expression
f(p)+alpha(p.first) smul (Lambda(p)-f(p)), where
f(p)=original_chart(free_H(x+p.first,p.second)). It proves:

- The entire original source zero section is unchanged wherever the actual
  original-axis chart equation and free-H zero law hold, for EVERY cutoff value.
- Cutoff zero gives the old chart-coordinate map; cutoff one gives Lambda.
- The ACTUAL coordinate jet is derived from the native free-H jet and this
  actual chart, including the product-source-model conversion; it is not a
  desired derivative input.
- The interpolation has EXACTLY the same full coordinate derivative at the
  center for every cutoff differentiable there. The derivative term involving
  the cutoff vanishes because both maps have the same actual value and jet.

expanded_actual_raw_mix_consumer internally produces the raw-data J and
proves BOTH actual center-jet leaves for every representative and every such
cutoff. No hcoord, compatibility, local addition or successful pasting input
survives in that raw consumer. This is a genuine CP2 LEAF, not global CP2 gluing.

## Empty family and exact consumers

compatible_of_empty_representatives uses the actual global free H to construct
FULL CompatiblePlumbingData when P.representatives is empty. The local matching
fields are then genuinely empty, with positive radius supplied by actual rooms.
actual_empty_global_compatibility exposes the expanded raw empty-family theorem.

exact_raw_jet_target has the unchanged frozen CP1 Prop.
expanded_actual_raw_jet_consumer is a literal original d/S/P-only signature
producing actual J and exact conjugated transitions. The record retains both
native branch jets, actual free H/frame/rank and original finite rooms.
expanded_actual_raw_mix_consumer exposes both derived interpolation leaves.
No full ORIGINAL A/D-only global compatibility consumer is claimed, since the
full nonempty-family producer has not finished.

## Real checkpoints and receipts

- Raw freeze: `{pathlib.Path(r['GlobalPlumbingTarget']['receipt']).name}` / CP00.
- CP1 actual raw producer: `{pathlib.Path(r['GlobalPlumbingMain']['receipt']).name}` / CP01.
- Actual native chart jets: `{pathlib.Path(r['GlobalPlumbingChartJets']['receipt']).name}`.
- CP2 coordinate leaves: `{pathlib.Path(r['GlobalPlumbingMix']['receipt']).name}` / CP02.
- Exact raw/leaf/empty consumers: `{pathlib.Path(r['GlobalPlumbingConsumers']['receipt']).name}`.
- ALL{v['owned_declaration_count']} std3/safety: `{pathlib.Path(r['AuditGlobalPlumbing']['receipt']).name}` / CP03.
- build/verification.json: all {v['compiler_attempts_checked']} real attempts, source/log/snapshot/object
  hashes, official435 binary/version, frozen chronology and consumer coverage.
- environment/supplier_bindings.json: {v['supplier_count']} named source/selected-object pins,
  all with genuine current-source matching successful supplier receipts.
- PROVENANCE.json, HANDOFF_FINAL.json, ARTIFACTS.json and build/PACKET_CHECK.json
  bind the exact local delivery and explicitly retain the FULL target's OPEN status.

All {len(failures)} failed compiler attempts remain immutable with logs and source snapshots:
'''
for p in failures:report+='- build/'+p.name+'\n'
report+='''
The failures concern actual syntax, real-linear product coordinates, point-dependent
native derivative rewriting and the standard/product manifold model conversion.
Current sources were fixed and recompiled. No failed snapshot or elaboration
placeholder is included in the accepted current proof; the all-owned gate checks
all current declarations recursively. Harmless linter suggestions remain in two
successful logs; neither is a kernel or safety failure.

## Exact honest remaining DAG

1. Prove uniform invertibility of convex NORMAL jets along each entire shrinking
   cutoff annulus, for every interpolation parameter in [0,1]. Equality of jets
   only at the center is proved here and does NOT by itself finish this step.
2. Shrink actual rooms so both coordinate maps and every interpolation stay in
   the SAME convex chart-target polydisk; choose supported source cutoffs and
   perform the finite disjoint smooth global pasting, proving the original zero
   section and full zero-section rank throughout every support annulus.
3. Apply the already available native rank-openness/compactness supplier to
   obtain one final source neighborhood and positive uniform normal radius,
   with exact BOTH-branch matching on smaller inner source rooms. Construct the
   frozen full CompatiblePlumbingData for nonempty P.
4. Only then expose the full ORIGINAL A/D-only consumer via the SAME-rich collar
   producer. No missing external supplier is alleged: the unclosed leaves are
   the actual finite interpolation/pasting proof and its control estimates.

Framing/obstruction vanishing, embedded or framed disk/DET, geometric cancellation,
proper infinite assembly, SAME-W product and the unconditional original theorem
remain further open. Even full immersed plumbing compatibility would not prove
global injectivity, disk embedding, zero framing or the original theorem.
'''
(root/'REPORT.md').write_text(report)
checks=[root/('CHECKPOINT0'+str(i)+'.json') for i in range(4)]
base={'task':'CX-CODEX1-ACTUAL-GLOBAL-PLUMBING-COMPATIBILITY','contract_user_reported':'88ed64841','status':status,'commit_sha':None,'no_git_used':True,'coordinator_commit_pending':True,'target_freeze':ref(root/'TARGET_FREEZE.json'),'verification':ref(root/'build/verification.json'),'report':ref(root/'REPORT.md'),'checkpoints':[ref(p) for p in checks],'owned_receipts':r,'owned_sources':[ref(p) for p in sorted((root/'source').glob('*.lean'))],'named_original_apis':[s['source'] for s in read(root/'environment/supplier_bindings.json')['suppliers']],'supplier_bindings':ref(root/'environment/supplier_bindings.json'),'failed_compiler_receipts':[ref(p) for p in failures],'metadata_failure_receipts':[ref(pathlib.Path(p)) for p in v['metadata_failure_receipts']],'remaining_gap_for_CP1':None,'remaining_gap_for_frozen_target':v['remaining_gap_for_frozen_target'],'temporary_core_hypotheses':[],'full_nonempty_target_status':'OPEN','remaining_DAG':v['remaining_DAG'],'raw_CP1_supplier':'Poincare4D.ActualGlobalPlumbingCompatibility.actualPlumbingJetTarget_holds','raw_CP2_leaf_supplier':'Poincare4D.ActualGlobalPlumbingCompatibility.expanded_actual_raw_mix_consumer','full_empty_supplier':'Poincare4D.ActualGlobalPlumbingCompatibility.actual_empty_global_compatibility','full_nonempty_supplier':None}
write(root/'PROVENANCE.json',base);write(root/'HANDOFF_FINAL.json',dict(base,provenance=ref(root/'PROVENANCE.json')))
excluded={root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'}
files=sorted(p for p in root.rglob('*') if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts)
write(root/'ARTIFACTS.json',{'scope':str(root),'commit_sha':None,'no_git_used':True,'status':status,'files':[{'path':str(p.relative_to(worktree)),'sha256':sha(p)} for p in files],'commit_paths':sorted(str(p.relative_to(worktree)) for p in files+list(excluded)),'objects_not_requested_for_commit':[ref(p) for p in sorted((root/'objects').glob('*.olean'))]})
print('Recorded honest partial packet with full target OPEN:',len(files),'files')
