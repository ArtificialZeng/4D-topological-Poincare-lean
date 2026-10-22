#!/usr/bin/env python3
import datetime,hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());write=lambda p,d:p.write_text(json.dumps(d,indent=2)+'\n')
v=read(root/'build/VERIFICATION.json');assert v['status']=='PASS';now=datetime.datetime.now(datetime.timezone.utc).isoformat();s=v['current_successful_receipts']
for num,kind,mods in [('00','FULL_EXACT_TARGET_FROZEN_WITH_EXPLICIT_RADIUS_MEMBERSHIP',['OriginalCutDefinitions','OriginalCutTarget']),('01','FINITE_ACTUAL_OPERATOR_BOUND_AND_STRICT_CONFINEMENT',['OriginalCutConfinement']),('02','ACTUAL_CLOSED_COVER_AND_BOTH_ORIGINAL_PORT_EMBEDDINGS',['OriginalCutGeometry','OriginalCutLocalPorts','OriginalCutJointPorts']),('03','ACTUAL_CONTINUOUS_SURJECTION_ALL_GENERATOR_AND_FRONTIER_LAWS',['OriginalCutDescent','OriginalCutConsumers','OriginalCutCompactAssembly','OriginalCutSeparation','OriginalCutAudit'])]:
 write(root/('CHECKPOINT'+num+'.json'),{'recorded_at':now,'kind':kind,'actual_source_bound_receipts':{m:s[m] for m in mods},'full_frozen_target':'OPEN','not_a_homeomorphism_claim':True,'new_commit_sha':None})
write(root/'PROVENANCE.json',{'recorded_at':now,'task':'CX-CODEX1-ACTUAL-ORIGINAL-CUT-PRESENTATION','contract_user_reported':'be03f852a6708bb8e078da9a8ff205d20bab721a','predecessor_math_host_user_reported':'5719a2334db9e2d8e852736f9998a9ba4791ead6','predecessor_metadata_user_reported':'239fc0e4f3f94e49a88eaacfd2ddef022722b59e','SHA_authority':'Task/user reported; no Git used','target_freeze':read(root/'TARGET_FREEZE.json'),'verification':v,'new_commit_sha':None,'no_git_used':True,'no_new_models':True,'no_foreign_writes':True})
write(root/'HANDOFF_FINAL.json',{'recorded_at':now,'status':'ACTUAL_CONFINEMENT_AND_PORT_GEOMETRY_PROVED_CANONICAL_SURJECTION_PROVED_FULL_HOMEOMORPHISM_OPEN','scope':str(root),'proved':v['proved']+['distinct actual local domains disjoint; outside/local intersections are literal original port points'],'actual_checkpoint':'Poincare4D.ActualPlumbingCutPresentation.actual_original_cut_checkpoint','raw_consumer':'Poincare4D.ActualPlumbingCutPresentation.expanded_original_raw_cut_checkpoint','canonical_map':'Poincare4D.ActualPlumbingCutPresentation.cutToGlobal','allowned':{'modules':v['owned_module_count'],'declarations':v['owned_declaration_count'],'private':v['private_declaration_count'],'internal_generated':v['internal_detail_declaration_count'],'std3_safety':'PASS'},'receipts':{m:s[m]['receipt'] for m in s},'full_frozen_target':'OPEN','remaining_gap':v['remaining_gap_for_frozen_target'],'remaining_DAG':v['remaining_DAG'],'resource_limitation':v['resource_limitation'],'report':str(root/'REPORT.md'),'manifest':str(root/'ARTIFACTS.json'),'new_commit_sha':None,'no_git_used':True,'coordinator_commit_pending':True})
fails='\n'.join('- `'+pathlib.Path(p).name+'`' for p in v['failure_receipts'])
report=f'''# Actual original cut presentation — constructive bounded checkpoint

**The exact full frozen homeomorphism target remains OPEN.** This packet proves
actual checkpoints1–2 and a substantial checkpoint3: a canonical continuous
SURJECTION from the genuine ordinary adjunction to the SAME original prescribed
quotient, with both generator equations and the ENTIRE original frontier normal
marking fixed pointwise. A surjection is not relabeled as a homeomorphism.

## Actual Lean results

- `step_equations` derives BOTH literal triangular equations from the retained
  Lambda transition. `finite_actual_operator_bound` constructs one positive
  operator bound over every actual representative, including the empty family.
  `quantitative_step_bound` bounds both source displacements by M*r/2.
  `actual_finite_confinement` chooses a=G.delta/2 and a genuinely positive r
  strictly below min(rmax,G.rho), proving every actual i-specific step lies
  STRICTLY within a/2 of both original centers. No confinement success is input.
- Definitions use the original S, representative labels, centers and steps:
  actual OutsideBase/Outside, two-ball LocalDomains, i-specific EqvGen LocalPiece,
  literal sphere×normal-disk Trace, original same-point ports and ordinary
  ActualCutAdjunction. Source membership is derived from G.source_interior.
- `original_parameters_cover` proves the actual finite closed outside/local
  cover; all local domains and the outside range are closed. Both local/outside
  spaces are compact when S is compact. `local_domains_pairwise` proves distinct
  actual local domains disjoint. `outside_local_overlap_port` proves every
  overlap is exactly a literal source-point port, not an assumed compatibility.
- `isClosedEmbedding_outside_port` derives joint injection and closed embedding
  from actual finite source separation and compact trace. Confinement proves
  local equivalence classes cannot touch a port: `local_port_untouched`.
  The actual sigma of local quotient maps is a quotient map; untouched compact
  trace images give `isClosedEmbedding_local_port` without assuming a Hausdorff
  local quotient or a desired embedding. BOTH port families are pairwise disjoint.
- `actual_port_coherence` is proved by the SAME original source point, not supplied
  as an input. `cutToGlobal` descends the actual local and outside generators
  through the ordinary adjunction topology. `continuous_cut_to_global` and
  `cut_to_global_surjective` are proved. `cut_to_global_outside`,
  `cut_to_global_local` and `cut_to_global_boundary` give exact original point
  formulas, including the whole frontier normal marking. `compact_actual_adjunction`
  proves compactness of this actual finite adjunction.
- `actual_original_cut_checkpoint` internally chooses all radii and delivers both
  actual port embeddings/disjointness, confinement and the canonical surjection
  with all generator/boundary equations. `expanded_original_raw_cut_checkpoint`
  has literal original d/S/P/hypotheses and rmax inputs, invokes the already
  proved G producer ONCE, and constructs the actual checkpoint. No replacement H,
  empty-P hypothesis, sign equality, successful port/equivalence input or reproof
  of H collision classification occurs.

## Full target freeze and faithful specification corrections

`OriginalCutTarget` retains the full adjunction HOMEOMORPHISM requirement,
BOTH port closed embeddings, BOTH pairwise-disjointness conclusions and all three
pointwise generator/frontier equations. Target002 compiled and was frozen before
confinement/descent/port core proofs.

The proposed text was not well typed for arbitrary a: `center+u` need not lie in
S. `CutRadius G a` therefore carries only 0<a<G.delta as an existential OUTPUT,
allowing the genuine literal membership proofs in definitions. It contains no
pasting, topology, equivalence or port-success fields. The definition-membership
constructor was compiled first as explicitly permitted by the task. Existing
`adjunctionLower` takes its i map implicitly; only that invalid argument syntax
was corrected. TARGET_FREEZE.json records both corrections. No mathematical
homeomorphism or marking requirement was removed.

## Kernel and receipt evidence

Official **Lean 4.35.0 Release** compiled all {v['owned_module_count']} owned
modules. The complete public/private/generated gate passed **ALL{v['owned_declaration_count']}
std3/safety**, including {v['internal_detail_declaration_count']} internal/generated
and {v['private_declaration_count']} private declarations. Only propext,
Classical.choice and Quot.sound are accepted; axioms, unsafe, partial and
implementedBy are rejected. This gate certifies the stated actual checkpoints,
not the still-open full homeomorphism target.

- Exact full freeze: `TARGET_FREEZE.json`, `OriginalCutTarget-002.json`.
- Confinement: `{pathlib.Path(s['OriginalCutConfinement']['receipt']).name}`.
- Actual geometry: `{pathlib.Path(s['OriginalCutGeometry']['receipt']).name}`,
  `{pathlib.Path(s['OriginalCutJointPorts']['receipt']).name}`.
- Actual descent and raw consumer: `{pathlib.Path(s['OriginalCutDescent']['receipt']).name}`,
  `{pathlib.Path(s['OriginalCutConsumers']['receipt']).name}`.
- Final all-owned gate: `{pathlib.Path(s['OriginalCutAudit']['receipt']).name}`.
- `build/VERIFICATION.json` binds every source/object/log/snapshot/environment,
  target chronology and named supplier source/object/receipt pins.
- `ARTIFACTS.json`, `build/PACKET_CHECK.json`, CHECKPOINT00–03 and HANDOFF_FINAL.json
  preserve the exact OPEN/PROVED distinction and final packet.

Every build uses autoImplicit=false, 8M heartbeats and a 240s wall timeout.
The reused working Darwin post-exit peak-RSS check is <=6GiB; maximum observed
peak is {v['max_peak_rss_bytes']} bytes. Live RSS cap remains unavailable in this
sandbox and is NOT claimed. No new resource/permission/global setting was changed.

All {v['compiler_attempts_checked']} actual compiler attempts and
{len(v['failure_receipts'])} failures, their logs and source snapshots are preserved.
Failures were actual specification/API argument syntax and Lean elaboration:
explicit subtype predicates and fixed dependent sigma fibers, quotient mk versus
mk', continuous-map preimages and explicit model points. Accepted current sources
all have exit0 receipts; no failed placeholder is in the accepted proof.

{fails}

All {v['predecessor_entries_preserved']} prior packet manifest entries are
byte-for-byte preserved. Only this exclusive scope was written. No Git, models,
foreign writes, push, dependency rebuild/whole-bank rehash, account/API/billing
change was used. Prior SHAs are task-reported; coordinator commit is pending.

## Exact remaining DAG

1. Prove that each global EqvGen class decomposes into equality or a class of
   exactly one actual local quotient; use strict confinement and the proved
   pairwise local-domain separation. At outside/local overlaps use the proved
   literal port reconstruction and existing ordinary adjunction coherence.
2. Prove the ACTUAL canonical `cutToGlobal` is injective, then construct a genuine
   continuous inverse/homeomorphism retaining its already proved two generator
   laws and entire frontier equation. Compactness of the actual adjunction is
   available; an appropriate target separation or direct closed-cover inverse
   continuity proof still needs to be supplied. This is the exact remaining
   proof leaf for the unchanged full target; no external missing supplier is alleged.
3. Only after this presentation: original-to-standard source/port/whole outer
   marking comparison, relative port straightening and actual orientation/sign
   compatibility. Neither generic compact S disk recognition nor equality of
   independent left/right determinant signs is claimed.
4. Framing-zero, embedded/framed Whitney disk/DET, geometric move/cancellation,
   proper assembly/product and the full Freedman theorem remain open.
'''
(root/'REPORT.md').write_text(report);print('Actual checkpoints recorded; exact full homeomorphism target remains OPEN')
