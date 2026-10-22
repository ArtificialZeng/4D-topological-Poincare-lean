#!/usr/bin/env python3
"""Record actual proof checkpoints and exact remaining geometric obligations."""
import datetime,hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
write=lambda p,d:p.write_text(json.dumps(d,indent=2)+'\n')
v=read(root/'build/VERIFICATION.json');assert v['status']=='PASS'
now=datetime.datetime.now(datetime.timezone.utc).isoformat();s=v['current_successful_receipts']
for num,kind,mods in [('00','LITERAL_EXACT_TARGET_FROZEN',['PlumbingCollisionTarget','PlumbingCollisionRawTarget','PlumbingCollisionQuotientTarget']),('01','ACTUAL_CHART_TARGET_COLLISION_AND_NATIVE_INJECTION',['PlumbingCollisionLocal','PlumbingCollisionNative']),('02','ACTUAL_COMPACT_BAD_PAIR_TUBE_AND_FULL_RAW_TARGET',['PlumbingCollisionCompact','PlumbingCollisionMain','PlumbingCollisionConsumers']),('03','EXPLICIT_RELATION_COMPACT_QUOTIENT_AND_BOUNDARY_MARKING',['PlumbingCollisionQuotient','PlumbingCollisionBoundary','PlumbingCollisionFinalConsumers','PlumbingCollisionAudit'])]:
 write(root/('CHECKPOINT'+num+'.json'),{'recorded_at':now,'kind':kind,'actual_source_bound_receipts':{m:s[m] for m in mods},'allowned_count':v['owned_declaration_count'] if num=='03' else None,'new_commit_sha':None,'no_git_used':True})
write(root/'PROVENANCE.json',{'recorded_at':now,'task':'CX-CODEX1-ACTUAL-PLUMBING-COLLISIONS','contract_user_reported':'c7854875e8c3b20621d60d868ecaea1b8f117357','previous_host_author_user_reported':'150b2b248f4789595b160a063027c0b5336285cd','previous_import_user_reported':'279f11445e4e7fb44e84a133ebeae44268310e80','independent_prior_PASS_user_reported':'0bee09475e94f94d8f406b2e1e194e955943af22','authority':'Task/user reported; Git never invoked','frozen_targets':[read(root/f) for f in ['TARGET_FREEZE.json','RAW_TARGET_FREEZE.json','QUOTIENT_TARGET_FREEZE.json']],'verification':v,'new_commit_sha':None,'no_git_used':True,'no_new_models':True,'no_foreign_writes':True})
write(root/'HANDOFF_FINAL.json',{'recorded_at':now,'status':'EXACT_COLLISION_AND_PRESCRIBED_QUOTIENT_TARGETS_PROVED','scope':str(root),'collision_theorem':'Poincare4D.ActualPlumbingCollisionClassification.actualPlumbingCollisionTarget_holds','raw_collision_consumer':'Poincare4D.ActualPlumbingCollisionClassification.expanded_original_raw_collision_consumer','quotient_theorem':'Poincare4D.ActualPlumbingCollisionClassification.actualPlumbingQuotientTarget_holds','raw_quotient_consumer':'Poincare4D.ActualPlumbingCollisionClassification.expanded_original_raw_quotient_consumer','boundary_no_identification':'Poincare4D.ActualPlumbingCollisionClassification.original_boundary_quotient_eq_iff','receipts':{m:s[m]['receipt'] for m in s},'allowned_std3_safety':{'module_count':v['owned_module_count'],'declaration_count':v['owned_declaration_count'],'private_count':v['private_declaration_count'],'internal_generated_count':v['internal_detail_declaration_count'],'status':'PASS'},'remaining_gap_for_assigned_targets':None,'resource_limitation':v['resource_limitation'],'remaining_DAG':v['remaining_DAG'],'report':str(root/'REPORT.md'),'manifest':str(root/'ARTIFACTS.json'),'verification':str(root/'build/VERIFICATION.json'),'new_commit_sha':None,'coordinator_commit_pending':True,'no_git_used':True})
failures='\n'.join('- `'+pathlib.Path(p).name+'`' for p in v['failure_receipts'])
report=f'''# Actual SAME-H finite plumbing collisions and prescribed quotient

**The literal assigned `actualPlumbingCollisionTarget` is PROVED.** The explicit
prescribed-relation compact quotient embedding, exact zero-section formula and
source-boundary no-identification theorem are also PROVED. Literal original
d/S/P consumers internally choose the sealed G producer exactly once per consumer.
No mathematical proof gap remains for these frozen targets.

The result uses arbitrary already-proved `CompatiblePlumbingData G`, the SAME H,
all actual P representatives, original centers and actual triangular transition.
It requires no InjOn d S, empty P, extra Boundaryless, framing, replacement H,
matching-success or collision-success hypothesis. Empty S and empty representatives
are not excluded.

## Actual proof checkpoints

1. `plumbing_step_equal` proves the global converse directly from BOTH original
   matching formulas and the retained conjugated transition. It requires only
   actual normal-radius membership. The step relation is defined independently
   of H equality using the two original source centers and Lambda transition.
2. `leftCollisionRoom` and `rightCollisionRoom` are actual open neighborhoods of
   the original two zero points. They include the source/normal matching bounds
   AND genuine membership of BOTH transformed coordinate values in the SAME
   original chart target. `local_collision_iff` applies inverse-chart injection
   only after those membership proofs, and derives the original triangular
   relation; `actual_transition` alone is not misused for the forward direction.
3. `native_zero_injection_room` uses G's actual native rank and real dimension 4
   to form a continuous linear equivalence. Actual target interior comes from
   G.zero and G.jets.free.source_interior on S. It consumes sealed
   `native_local_inverse` and `local_diffeomorph_injection_room`; it does not
   reprove IFT or assert G.Omega is contained in the free Omega.
4. `zero_pair_good_near` handles diagonal pairs by this native local injection,
   off-diagonal coincident pairs by P.representative_orbits/mate_swap and the
   actual paired chart rooms, and distinct-image pairs by continuity and T2.
   `compact_actual_collision_room` defines ACTUAL bad equal-image pairs outside
   equality/step/reverse, excludes their closure around EVERY compact zero pair,
   and applies generalized_tube_lemma. This adapts the named compact-injection
   proof to the prescribed relation; the old theorem with its absent InjOn
   premise is never called.
5. `actualPlumbingCollisionTarget_holds` applies actual compact_source_normal_radius
   to that SAME H room intersected with G's original domain, then takes a
   positive smaller radius strictly below G.rho. It produces ONE open O containing
   S, O subset G.Omega, and the exact all-p/all-q collision IFF on O×ball r.
6. `prescribedPlumbingSetoid` is literally EqvGen(originalPlumbingStep) restricted
   to compact D=S×closedBall(r/2); it is NOT defined as H's kernel.
   `actualPlumbingQuotientTarget_holds` proves its equivalence with H equality
   using classification on the SAME radius and induction on EqvGen. Quotient.lift
   descends the actual H, with exact value formula. The compact quotient maps
   continuously and injectively to T2 X, hence is an actual IsClosedEmbedding.
   Its zero section maps exactly to d.
7. `step_source_interior` uses G.source_interior for BOTH endpoints.
   `prescribed_eq_or_interior` proves even the equivalence closure either leaves
   a point unchanged or has both endpoints in interior S. Consequently
   `original_boundary_quotient_eq_iff` proves that a parameter with source in
   frontier S has NO additional identified point. The quotient value formula
   retains the original H(z,w) boundary normal marking pointwise.

## Kernel, safety and receipt evidence

Official **Lean 4.35.0 Release**, SHA256
`{v['official_compiler']['sha256']}`, compiled all **{v['owned_module_count']}**
owned modules. The all-owned/public/private/generated audit passed
**ALL{v['owned_declaration_count']} std3/safety**, including
{v['internal_detail_declaration_count']} internal/generated and
{v['private_declaration_count']} private declarations. It rejects nonstandard
axioms, unsafe, partial and implementedBy declarations. Exact consumers print
only propext, Classical.choice and Quot.sound.

- Frozen literal target: `TARGET_FREEZE.json`, `PlumbingCollisionTarget-001.json`.
- Actual local branches/native inverse: CHECKPOINT01.
- Actual compact closure/tube and full target: CHECKPOINT02;
  `{pathlib.Path(s['PlumbingCollisionMain']['receipt']).name}` and
  `{pathlib.Path(s['PlumbingCollisionConsumers']['receipt']).name}`.
- Literal prescribed quotient and original boundary marking: CHECKPOINT03;
  `{pathlib.Path(s['PlumbingCollisionQuotient']['receipt']).name}`,
  `{pathlib.Path(s['PlumbingCollisionBoundary']['receipt']).name}`,
  `{pathlib.Path(s['PlumbingCollisionFinalConsumers']['receipt']).name}`.
- All-owned gate: `{pathlib.Path(s['PlumbingCollisionAudit']['receipt']).name}`.
- Exact source/object/log/snapshot/environment/chronology/API verification:
  `build/VERIFICATION.json`; final manifest `ARTIFACTS.json` and
  `build/PACKET_CHECK.json`.

All final accepted builds enforce a **240-second wall timeout**, 8,000,000
heartbeats and autoImplicit=false. Darwin getrusage records peak RSS after each
build and checks it against 6 GiB; the largest measured peak is
{v['max_peak_rss_bytes']} bytes. A live RSS cap is **not enforced**: the sandbox
denied ps and rejected setrlimit changes; /usr/bin/time -l also failed at a denied
sysctl. Those capability observations and the actual failed compiler-wrapper
receipt are preserved in `environment/RSS_CAPABILITY_OBSERVATIONS.json` and
`PlumbingCollisionTarget-002.json`. This is an explicit resource-control
limitation, not a mathematical missing input. No hard RSS enforcement is claimed.

## Preservation and failures

All {v['predecessor_entries_preserved']} entries of the preceding packet manifest
remain byte-for-byte unchanged. Only this NEW exclusive scope was written.
There was no Git/model dispatch/push/foreign write, dependency rebuild, whole-bank
rehash or account/API/billing change. Named source/object/receipt pins are in
VERIFICATION.json. Host SHAs are task-reported and were not verified with Git;
no new commit SHA is claimed, and coordinator commit is pending.

Every one of the {v['compiler_attempts_checked']} compiler attempts is checked,
including {len(v['failure_receipts'])} failures with immutable source snapshots
and logs. Failures were actual Lean elaboration issues (point/model inference,
zero normalization, explicitly typed compositions, compact-space conversion),
one premature dependent build, and the sandbox-denied RSS monitor. All were
preserved; every current proof source has a successful final official receipt.

{failures}

## Exact remaining geometric DAG

1. Compare this ACTUAL prescribed-relation quotient with standardized
   FiniteKinkPlumbing.Space sign: enumerate actual representatives, compare the
   punctured source/outside and all port parametrizations, absorb actual real
   triangular changes with correct sign/orientation, and prove all face and
   retained outer-marking equations. No standardized model or sign normalization
   is assumed or claimed here. Literal lens-to-standard outer solid-torus marking
   recognition is part of that next marked comparison.
2. Prove original framing-zero obstruction vanishes and construct the required
   embedded/framed Whitney disk and DET inputs.
3. Prove geometric Whitney move/cancellation, proper assembly/product and the
   original global theorem.

A compact quotient embedding alone does not prove a rounded smooth kinky handle,
a zero attaching framing, DET, cancellation or the original theorem.
'''
(root/'REPORT.md').write_text(report)
print('CHECKPOINT00-03, REPORT, PROVENANCE and HANDOFF_FINAL written; full exact targets proved; next marked comparison OPEN')
