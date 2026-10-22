#!/usr/bin/env python3
"""Record the full direct inverse proof without rewriting sealed checkpoints."""
import datetime,hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());write=lambda p,d:p.write_text(json.dumps(d,indent=2)+'\n')
v=read(root/'build/CONTINUATION_VERIFICATION.json');assert v['status']=='PASS'
now=datetime.datetime.now(datetime.timezone.utc).isoformat();s=v['current_successful_receipts']
for num,kind,mods in [('04','UNCHANGED_FULL_TARGET_FROZEN_AND_ACTUAL_CLOSED_COVER_QUOTIENT',['OriginalCutInverseTarget','OriginalCutCoverQuotient']),('05','ACTUAL_CONTINUOUS_PARAMETER_INVERSE_AND_EQVGEN_DESCENT',['OriginalCutContinuousInverse']),('06','BOTH_INVERSE_LAWS_FULL_HOMEOMORPHISM_AND_LITERAL_RAW_CONSUMER',['OriginalCutHomeomorphism','OriginalCutFullRawTarget','OriginalCutFullConsumers']),('07','ORIGINAL_AD_FULL_CONSUMER_AND_ALL_OWNED_GATE',['OriginalCutADTarget','OriginalCutADConsumer','OriginalCutCompletionAudit'])]:
 write(root/('CHECKPOINT'+num+'.json'),{'recorded_at':now,'kind':kind,'actual_source_bound_receipts':{m:s[m] for m in mods},'unchanged_full_target':'PROVED' if num in ['06','07'] else 'see CHECKPOINT06','new_commit_sha':None,'no_git_used':True})
accounting={'continuation_started_at_UTC':'2026-10-22 08:41:27 UTC','sealed_at':now,'parent_task_run_bound_minutes':30,'per_compiler_attempt_timeout_seconds':240,'per_compiler_attempt_maxHeartbeats':8000000,'official_compiler':'4.35.0 Release','prior_author_task_reported':'3ffdf68a2beb7141d9fa624504501f6d4b3d516c','prior_import_task_reported':'182d03ec2106e73b820ca236ce644a82951c58fb','prior_run_ended_successfully_at_task_reported':'2026-10-22 08:38:06 UTC','prior_termination_was_auth_or_quota_failure':False,'compiler_attempts_total_in_scope':v['compiler_attempts_checked'],'compiler_failures_preserved':len(v['failure_receipts']),'predecessor_manifest_entries_preserved':v['predecessor_entries_preserved'],'source_history_policy':'all sealed source, old status/report/provenance, prior successful receipts and every failure preserved; new modules and continuation metadata only','resource_limitation':v['resource_limitation'],'new_commit_sha':None}
write(root/'CONTINUATION_RUN_ACCOUNTING.json',accounting)
write(root/'PROVENANCE_COMPLETION.json',{'recorded_at':now,'task':'CX-CODEX1-ACTUAL-ORIGINAL-CUT-PRESENTATION/CONTINUATION','integration_contract_user_reported':'a05d398a6c7085d97efce8a80eb8ae500ad294c7','SHA_authority':'Task/user reported; Git was never invoked','original_source_target_unchanged':True,'freezes':[read(root/n) for n in ['TARGET_FREEZE.json','CONTINUATION_TARGET_FREEZE.json','CONTINUATION_RAW_TARGET_FREEZE.json','CONTINUATION_AD_TARGET_FREEZE.json']],'verification':v,'run_accounting':accounting,'new_commit_sha':None,'no_git_used':True,'no_new_models':True,'no_foreign_writes':True})
handoff={'recorded_at':now,'status':'UNCHANGED_FULL_ORIGINAL_CUT_HOMEOMORPHISM_TARGET_PROVED','scope':str(root),'exact_full_theorem':'Poincare4D.ActualPlumbingCutPresentation.actualOriginalCutPresentationTarget_holds','actual_homeomorphism':'Poincare4D.ActualPlumbingCutPresentation.actualCutHomeomorph','actual_inverse':'Poincare4D.ActualPlumbingCutPresentation.globalToCut','literal_raw_consumer':'Poincare4D.ActualPlumbingCutPresentation.expanded_original_full_cut_consumer','literal_original_AD_consumer':'Poincare4D.ActualPlumbingCutPresentation.expanded_original_AD_full_cut_consumer','actual_continuous_inverse':'CONSTRUCTED_AND_PROVED','extra_Hausdorff_quotient_assumption':False,'remaining_gap_for_frozen_target':None,'remaining_DAG':v['remaining_DAG'],'allowned':{'modules':v['owned_module_count'],'declarations':v['owned_declaration_count'],'private':v['private_declaration_count'],'internal_generated':v['internal_detail_declaration_count'],'std3_safety':'PASS'},'receipts':{m:s[m]['receipt'] for m in ['OriginalCutInverseTarget','OriginalCutCoverQuotient','OriginalCutContinuousInverse','OriginalCutHomeomorphism','OriginalCutFullConsumers','OriginalCutADConsumer','OriginalCutCompletionAudit']},'verification':str(root/'build/CONTINUATION_VERIFICATION.json'),'report':str(root/'CONTINUATION_REPORT.md'),'manifest':str(root/'CONTINUATION_ARTIFACTS.json'),'historical_reports':'All earlier OPEN reports remain byte-for-byte unchanged and are superseded ONLY by this completion status','resource_limitation':v['resource_limitation'],'new_commit_sha':None,'coordinator_commit_pending':True,'no_git_used':True}
write(root/'HANDOFF_COMPLETION.json',handoff)
fails='\n'.join('- `'+pathlib.Path(p).name+'`' for p in v['failure_receipts'])
report=f'''# Actual original cut presentation — full direct inverse completion

**The unchanged full frozen `actualOriginalCutPresentationTarget` is PROVED.**
The literal full original d/S/P consumer and original A/D-only consumer are also
PROVED. No mathematical gap remains for this exact cut-presentation contract.
The standardized signed/relative port/source/whole outer marking comparison and
later original geometric theorem remain OPEN.

This continuation adds nine new modules to the SAME scope. All
{v['predecessor_entries_preserved']} entries of the sealed ALL110 predecessor
manifest are verified byte-for-byte unchanged, including every prior source,
receipt, failure, REPORT.md, TARGET_FREEZE.json, PROVENANCE.json, HANDOFF_FINAL.json,
ARTIFACTS.json and old run verification. Their FULL-target OPEN statements are
historical and are superseded only by this report and HANDOFF_COMPLETION.json.
No source/helper/target from the predecessor was overwritten.

## Actual inverse construction

1. `coverParameter` maps the actual finite sum of original local source domains
   and outside parameters to ORIGINAL CompactParameters S r. It is a continuous
   surjection by the proved finite closed cover. `coverParameter_quotient` uses
   compactness of this actual finite source sum and the Hausdorff original
   parameter subspace of ℂ×ℂ to prove it is a quotient map. There is NO additional
   Hausdorff assumption on PrescribedPlumbingQuotient.
2. `coverCut` maps these SAME source representatives into the actual ordinary
   adjunction. `outside_local_cut_equal` reconstructs the actual shared port and
   applies original adjunction coherence. `coverCut_fiber_equal` proves agreement
   on all fibers: local/local by original local-domain separation, outside/local
   by that exact reconstructed port, outside/outside by the literal source
   inclusion. No desired overlap compatibility is an input.
3. `parameterToCut` chooses a cover representative. `parameter_to_cut_cover`
   proves its value is independent of the representative, on EVERY original
   source parameter. `parameter_to_cut_continuous` derives actual continuity from
   the established quotient map and continuous coverCut. It does not assume a
   successful inverse, injection, standard disk or quotient separation.
4. `parameter_to_cut_step` uses the already-produced strict a/2 confinement to
   put BOTH endpoints of every i-specific original step in ONE original local
   domain. Their values agree by that ACTUAL local quotient relation.
   `parameter_to_cut_respects` performs EqvGen induction for the ORIGINAL global
   relation. `globalToCut` is the resulting quotient descent, and its continuity
   follows from the actual continuous parameter map and quotient topology.
5. `global_to_cut_left_inverse` and `global_to_cut_right_inverse` prove BOTH
   inverse laws on adjunction generators and global quotient representatives.
   `actualCutHomeomorph` uses forward map EXACTLY `cutToGlobal` and inverse EXACTLY
   `globalToCut`, with both continuity proofs. No quotient-Hausdorff detour,
   abstract equivalence-as-input or conditional success wrapper is used.
6. `actualOriginalCutPresentationTarget_holds` consumes the SAME actual finite
   checkpoint radii and data, retains BOTH actual port closed embeddings and
   disjointness, and fills the exact old full target. Existing outside/local
   generator equations and ENTIRE original frontier normal marking hold pointwise
   because the forward map is unchanged. S/P/G, centers, Lambda transition and
   original H are never replaced. Arbitrary rmax>0 and finite possibly empty P/S
   remain allowed.
7. `expanded_original_full_cut_consumer` has literal original d/S/P/hd/compactness/
   contractibility/rank/interiority/centers/rmax inputs, chooses the sealed G
   producer exactly ONCE and outputs the full actual cut presentation.
   `expanded_original_AD_full_cut_consumer` consumes the original A/D producer
   once, retains THAT rich W/F/protected beta/packet/G, and applies this full
   theorem to THAT compact original lens source. All original marking equations
   remain literal source-point equations. No standard signed model is asserted.

## Kernel, freezes and exact receipts

Official **Lean 4.35.0 Release**, SHA256
`{v['official_compiler']['sha256']}`, compiled all **{v['owned_module_count']}**
owned modules. The complete old+new public/private/generated audit passed
**ALL{v['owned_declaration_count']} std3/safety**, including
{v['internal_detail_declaration_count']} internal/generated and
{v['private_declaration_count']} private declarations. It rejects nonstandard
axioms, unsafe, partial and implementedBy declarations. The full target and
both full consumers print only propext, Classical.choice and Quot.sound.

- Exact unchanged target alias: `CONTINUATION_TARGET_FREEZE.json` and
  `build/OriginalCutInverseTarget-001.json`, before continuation core sources.
- Actual cover quotient/fiber construction: `build/OriginalCutCoverQuotient-002.json`.
- Actual continuous inverse/descent: `build/OriginalCutContinuousInverse-002.json`.
- BOTH inverse laws and exact full target: `build/OriginalCutHomeomorphism-001.json`.
- Literal raw target/consumer: `CONTINUATION_RAW_TARGET_FREEZE.json` and
  `build/OriginalCutFullConsumers-001.json`.
- Original A/D target/consumer: `CONTINUATION_AD_TARGET_FREEZE.json` and
  `build/OriginalCutADConsumer-001.json`.
- Final ALL153 audit: `build/OriginalCutCompletionAudit-001.json`.
- `build/CONTINUATION_VERIFICATION.json` verifies all source/object/environment/
  log/snapshot hashes, target chronology, literal consumers, original supplier
  pins and preserved prior manifest entries. `CONTINUATION_ARTIFACTS.json` and
  `build/CONTINUATION_PACKET_CHECK.json` bind the final packet.

The old exact full target remains unchanged and was independently frozen before
all predecessor proofs; the new alias was compiled/frozen before continuation
core proofs. Each literal raw/original target was additionally frozen before its
consumer. These later consumer freezes are not misrepresented as preceding the
already-frozen exact-type core theorem.

All attempts have autoImplicit=false, 8M heartbeats and enforced 240s wall timeout.
The unchanged working post-exit Darwin peak-RSS check is <=6GiB; maximum peak
observed is {v['max_peak_rss_bytes']} bytes. Live RSS enforcement is unavailable
and is NOT claimed. No resource settings/permissions were changed.

## Preserved failures and run accounting

All {v['compiler_attempts_checked']} actual compiler attempts are checked,
including {len(v['failure_receipts'])} failures, immutable source snapshots and
logs. The three continuation failures were ordinary elaboration/argument issues:
explicit sigma family/source point equality for cover overlap, explicit original
cover representative when deriving the local generator law, and preserving API
parameter name r while renaming A/D output variables. Current modules all have
source-matching exit0 receipts. No failed attempt was deleted or relabeled.

{fails}

Prior author task-reported `3ffdf68a2beb7141d9fa624504501f6d4b3d516c`, import
`182d03ec2106e73b820ca236ce644a82951c58fb`, continuation contract
`a05d398a6c7085d97efce8a80eb8ae500ad294c7`. The preceding run ended successfully
08:38:06UTC per task; no authentication/quota failure is alleged. This actual
continuation began 08:41:27UTC; CONTINUATION_RUN_ACCOUNTING.json records its seal
and bounded compiler accounting. No Git/model dispatch/foreign write/push,
dependency rebuild or whole-bank rehash, account/API/billing or global setting
change was used. No new commit SHA is claimed; coordinator commit is pending.

## Exact remaining geometric DAG beyond the completed target

1. Compare the actual original cut presentation with standardized
   FiniteKinkPlumbing.Space sign using exact local/outer port diagrams, source
   disk comparison and the pointwise ENTIRE original attaching region.
2. Prove actual orientation compatibility for independent left/right normal
   determinant signs; perform relative port straightening with appropriate
   spatial support. The mere linear isotopy endpoint is not asserted to supply
   this relative construction, and generic compact S is not asserted to be a disk.
3. Prove framing-zero, required embedded/framed Whitney disk and DET, geometric
   move/cancellation, proper assembly/product and the full original theorem.

The cut HOMEOMORPHISM target is closed; these subsequent standard-model and
geometric obligations remain separate and are not hidden as its hypotheses.
'''
(root/'CONTINUATION_REPORT.md').write_text(report)
print('Full completion records written: CHECKPOINT04-07, continuation report/provenance/handoff/run accounting; predecessor unchanged')
