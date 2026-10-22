#!/usr/bin/env python3
"""Write new continuation checkpoint records; preserve every predecessor byte."""
import datetime,hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
write=lambda p,d:p.write_text(json.dumps(d,indent=2)+'\n')
v=read(root/'build/CONTINUATION_VERIFICATION.json');assert v['status']=='PASS'
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
success=v['current_successful_receipts']
for number,kind,modules in [
 ('04','EXACT_OLD_FULL_ALIAS_FROZEN_BEFORE_CONTINUATION_CORE',['PlumbingPastingAssemblyTarget']),
 ('05','ACTUAL_ORIGINAL_SOURCE_FINITE_ASSEMBLY',['PlumbingPastingTranslated','PlumbingPastingAssembly']),
 ('06','EXACT_OLD_FULL_TARGET_AND_ORIGINAL_AD_PROVED_ALL193',['PlumbingPastingUniform','PlumbingPastingRawTarget','PlumbingPastingFinalConsumers','PlumbingPastingOriginalTarget','PlumbingPastingOriginalConsumer','PlumbingPastingAuditFinal'])]:
 write(root/('CHECKPOINT'+number+'.json'),{'recorded_at':now,'kind':kind,'modules':{m:success[m] for m in modules},'verification':str(root/'build/CONTINUATION_VERIFICATION.json'),'verification_sha256':sha(root/'build/CONTINUATION_VERIFICATION.json'),'full_raw_target':'PROVED' if number=='06' else 'see CHECKPOINT06','new_commit_sha':None,'no_git_used':True})
provenance={'recorded_at':now,'task':'CX-CODEX1-ACTUAL-GLOBAL-PLUMBING-PASTING/CONTINUATION','integration_contract_user_reported':'b80bcefc7aa1f67e808393700b73aa1178a5d084','predecessor_author_user_reported':'e07048ffe8f21212158af72e6c52e74ad1f05739','predecessor_import_user_reported':'2523c7143ba83574a6b36adc04b4de0df45b69b6','sha_authority':'Task/user reported; no Git command used','old_packet_preservation':'97 predecessor manifest entries verified byte-for-byte, including sealed sources, receipts, reports and failures','target':'Poincare4D.ActualGlobalPlumbingCompatibility.actualGlobalPlumbingCompatibilityTarget','target_alias_freeze':read(root/'CONTINUATION_TARGET_FREEZE.json'),'literal_raw_consumer_freeze':read(root/'CONTINUATION_RAW_FREEZE.json'),'original_AD_consumer_freeze':read(root/'CONTINUATION_ORIGINAL_FREEZE.json'),'freeze_chronology':'Exact old full alias compiled and frozen before new construction sources. Expanded identical raw signature separately frozen before its consumer; original A/D target frozen before its consumer.','construction':['actual translated SupportedBranchPiece on original z,w with native joint smoothness, original zero, full native zero-section rank, off-support and plateau laws','finiteDisjointPaste instantiated on P.representatives × Bool, both sides of every original representative','actual source cylinders pairwise disjoint by original finite sourceClosedBall rooms','closed translated smaller polydisk supports strictly inside source cylinders','finite positive minima retain source/normal plateau radii, original room and source-interior radii','uniform_native_full_rank_room applied to SAME assembledH, compact original S, yields ONE source Omega and positive normal room','exact original CompatiblePlumbingData record constructed without further frame fields','original A/D-only SAME-rich-collar producer consumed once; SAME W, protected beta and B.points flow into exact compatibility result'],'temporary_core_hypotheses':[],'desired_success_inputs':[],'full_raw_target_status':'PROVED','original_AD_status':'PROVED','original_geometric_theorem_status':'OPEN','verification':v,'no_git_used':True,'no_new_models':True,'no_foreign_writes':True,'no_dependency_rebuild':True,'no_new_dependency_overlay':True,'selected_existing_banks_added':'SameRich and its four sealed prerequisite banks only; source/object/receipt pins retained','new_commit_sha':None}
write(root/'PROVENANCE_CONTINUATION.json',provenance)
handoff={'status':'EXACT_OLD_FULL_RAW_TARGET_AND_ORIGINAL_AD_CONSUMER_PROVED','recorded_at':now,'scope':str(root),'core_theorem':'Poincare4D.ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds','raw_consumer':'Poincare4D.ActualGlobalPlumbingPasting.expanded_original_raw_plumbing_consumer','original_AD_consumer':'Poincare4D.ActualGlobalPlumbingPasting.expanded_original_AD_plumbing_consumer','theorem_source':str(root/'source/PlumbingPastingUniform.lean'),'raw_consumer_source':str(root/'source/PlumbingPastingFinalConsumers.lean'),'original_AD_source':str(root/'source/PlumbingPastingOriginalConsumer.lean'),'allowned':{'module_count':v['owned_module_count'],'declaration_count':v['owned_declaration_count'],'private_count':v['private_declaration_count'],'generated_internal_count':v['internal_detail_declaration_count'],'std3_safety':'PASS'},'receipts':{m:success[m]['receipt'] for m in ['PlumbingPastingAssemblyTarget','PlumbingPastingTranslated','PlumbingPastingAssembly','PlumbingPastingUniform','PlumbingPastingFinalConsumers','PlumbingPastingOriginalTarget','PlumbingPastingOriginalConsumer','PlumbingPastingAuditFinal']},'verification':str(root/'build/CONTINUATION_VERIFICATION.json'),'report':str(root/'CONTINUATION_REPORT.md'),'manifest':str(root/'CONTINUATION_ARTIFACTS.json'),'remaining_gap_for_assigned_raw_target':None,'remaining_geometric_DAG':v['remaining_geometric_DAG'],'old_reports':'Unmodified historical checkpoint reports; their OPEN status is superseded by this continuation only','new_commit_sha':None,'coordinator_commit_pending':True,'no_git_used':True}
write(root/'HANDOFF_CONTINUATION.json',handoff)
failures='\n'.join('- `'+pathlib.Path(p).name+'`' for p in v['failure_receipts'])
report=f'''# Actual global native plumbing — full continuation proof

**The exact old full raw target is PROVED**, including nonempty representative
families. The original A/D-only expanded consumer is also PROVED. There is no
remaining proof gap for this assigned contract. The geometric framing-zero,
embedded/framed disk, DET, Whitney move/cancellation, proper assembly/product
and original theorem remain OPEN.

This continuation adds nine modules in the SAME scope and preserves all 97
entries of the ALL89 predecessor manifest byte-for-byte. In particular,
REPORT.md, TARGET_FREEZE.json, PROVENANCE.json, HANDOFF_FINAL.json, ARTIFACTS.json,
all sealed source modules, and all prior failed attempts remain untouched.
Their earlier FULL-target OPEN statements are historical; this new report and
HANDOFF_CONTINUATION.json supply the current status.

## Constructive proof

1. `SupportedBranchPiece.toOriginal` translates u to z-center in the original
   product model. It proves native joint smoothness, H(z,0)=d z, the entire
   zero-section derivative rank, exact inner Lambda plateaus and equality with
   the original free map off translated closed smaller polydisk support.
2. `assemble_actual_family` instantiates the existing `finiteDisjointPaste`
   with the ACTUAL finite labels `(representative, Bool)`. Both original branches
   of EVERY representative occur. Original closed source rooms prove pairwise
   disjoint source cylinders. The SINGLE `assembledH` is jointly smooth,
   preserves the original zero section, has full native rank along that whole
   section, and has both exact original-chart plateaus. No successful pasted H,
   interpolation certificate, empty-family premise or desired rank input occurs.
3. `complete_actual_assembly` chooses actual positive finite lower bounds for
   all branch plateau radii and source-interior rooms, including the empty
   finite-family case. It applies the existing `uniform_native_full_rank_room`
   to this SAME `assembledH` and compact original S, obtaining ONE open Omega
   containing S and a uniform positive normal radius. Finite minima retain
   both plateau rooms and the old source radius. It fills every EXACT old
   `CompatiblePlumbingData` field, including the original triangular conjugated
   transition. No additional free-frame output is invented.
4. `exact_old_full_raw_target_holds` proves the original frozen
   `ActualGlobalPlumbingCompatibility.actualGlobalPlumbingCompatibilityTarget`.
   `expanded_original_raw_plumbing_consumer` exposes its literal d/S/P signature.
   `expanded_original_AD_plumbing_consumer` internally consumes the sealed
   SAME-rich producer once from original A, D and boundary equality, then applies
   the full raw theorem to THAT protected beta and its original packet. The
   same rich collar W, filling F and protected source K are retained.

## Kernel and safety evidence

Official Lean **4.35.0 Release**, compiler SHA256
`{v['official_compiler']['sha256']}`, compiled all **{v['owned_module_count']}**
owned modules. The all-owned/private/generated gate passed **ALL{v['owned_declaration_count']}
std3/safety**, including {v['internal_detail_declaration_count']} internal/generated
and {v['private_declaration_count']} private declarations. It rejects nonstandard
axioms, unsafe, partial and implementedBy declarations. The full raw and original
A/D consumers explicitly print only propext, Classical.choice and Quot.sound.

- Exact old alias frozen before new proof sources: `CONTINUATION_TARGET_FREEZE.json`
  and `build/PlumbingPastingAssemblyTarget-001.json`.
- Original-source native transport: `build/PlumbingPastingTranslated-002.json`.
- Actual finite family assembly: `build/PlumbingPastingAssembly-002.json`.
- Full exact old record/raw theorem: `build/PlumbingPastingUniform-002.json`.
- Literal raw consumer: `build/PlumbingPastingFinalConsumers-001.json`.
- Original A/D consumer: `build/PlumbingPastingOriginalConsumer-002.json`.
- ALL193 audit: `build/PlumbingPastingAuditFinal-001.json`.
- Source/object/environment/log/snapshot/chronology verification:
  `build/CONTINUATION_VERIFICATION.json`.
- Final manifest: `CONTINUATION_ARTIFACTS.json`; packet check:
  `build/CONTINUATION_PACKET_CHECK.json`.

The exact alias was frozen before the continuation construction. The literal
expanded raw target was separately frozen before its consumer (after the already
exact-type core proof); the original A/D target was frozen before its consumer.
Existing original supplier banks were added to a NEW continuation configuration
without overwriting prior environment bytes, rebuilding dependencies or creating
an overlay. Selected native-rank and SAME-rich source/object/receipt hashes are
pinned. Existing linter suggestions are informational; every accepted compiler
receipt exits 0.

## Preserved failures and authority

All {v['compiler_attempts_checked']} compiler attempts are verified, including
{len(v['failure_receipts'])} failed attempts and their immutable source snapshots
and logs. The earlier metadata failure also remains intact. The six new failures
were ordinary elaboration/import issues: unfolding translated membership,
continuous support preimage, ball-subset syntax, eliminating Exists into data
(corrected to a Nonempty theorem), locating sealed original banks/qualifying Plane,
and explicitly providing inverse-homeomorphism membership. No failure was deleted.

{failures}

User/task-reported predecessor author `e07048ffe8f21212158af72e6c52e74ad1f05739`,
import `2523c7143ba83574a6b36adc04b4de0df45b69b6`, continuation contract
`b80bcefc7aa1f67e808393700b73aa1178a5d084`. No Git, model dispatch, push, foreign
write or account/API/billing change was used. No new commit SHA is claimed;
coordinator commit is pending.

## Remaining geometric DAG beyond this completed contract

1. Prove the ORIGINAL relative framing-zero obstruction vanishes.
2. Construct the required embedded/framed Whitney disk and DET inputs.
3. Prove the geometric Whitney move/cancellation.
4. Complete proper assembly/product and the original global theorem.

Full H injectivity and an embedded/framed disk are not consequences claimed by
this compatibility theorem.
'''
(root/'CONTINUATION_REPORT.md').write_text(report)
print('CONTINUATION_RECORDS_WRITTEN: CHECKPOINT04-06, report, provenance, handoff; predecessor untouched')
