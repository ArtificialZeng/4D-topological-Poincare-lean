# HANDOFF — LEAD-CX-PCOLL-A2 continuation 4

2026-11-14. PARTIAL; stop at the mathematical gaps below. Claude remains lead. Original poincare_4d_topological is INCOMPLETE. No questions or external approvals pending.

## Status per requested item

1. DONE: PCA2Certified proves the frozen certified target with EXACTLY the five hypotheses of accepted MainS, at the produced collar's own eta/profile and actual rho.
2. PARTIAL: PCA2InjAngles supplies every actual angular window. PCA2InjRegions separates opposite ports and proves whole-chart overlaps. PCA2InjMain proves complete same-cone injection, opposite-cone exclusion and fundamental closed-core injection. FundamentalInjectivityProduced remains open.
3. PARTIAL: PCA2EmbMain proves an actual relative polar half-space open chart into the block, including its closed normal face. It proves phase-window injection from the fundamental input and isolates actual continuity/openness. EmbProduced remains open.
4. Audit DONE; requested PCA2MainS2 reduction NOT proved. Both final target theorems retain all four Produced predicates. No new weaker target was substituted.

## Official exits, all 001: 0

PCA2Certified (probe 068), PCA2AngleBounds (072), PCA2InjAngles (075), PCA2InjRegions (076), PCA2InjMain (078), PCA2EmbMain (082), PCA2Audit5 (083). All source hashes match their receipts; no watchdog kills. No accepted module was edited or rebuilt. New files are <=164 lines (requested limit 300).

Audit5: 29 modules, 366 declarations, 259 theorem declarations, closure 43634, exactly propext/Quot.sound/Classical.choice. Unknown constants throw. The superseded UniformAssemblyAvailable is rejected from closure. Both frozen statement hashes and staged SBA5R4Certified provenance verify. PROVENANCE5.json and FROZEN_INPUTS5.sha256 identify the output.

## Exact final certified theorem — CONDITIONAL

```lean
Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2_of_junctionSmall
    (hJ : junctionSmallTarget)
    (hT : PCA2.OffTubesAnnulusProduced hJ)
    (hI : PCA2.FundamentalInjectivityProduced hJ)
    (hE : PCA2.EmbProduced hJ)
    (hS : PCA2.SmoothNegProduced hJ) : pcollA2CertifiedTargetR2
```

The accepted pcollA2TargetR2_of_junctionSmall has the identical hypothesis list and conclusion pcollA2TargetR2. Each Produced predicate is the accepted actual-chosen-output definition. None was renamed or changed. Joint satisfiability of the four predicates is still unproved; these conditionals are not a completed A2 result.

## Exact mathematical gaps

- Global injection: within local/outside pieces, pass from actual block equality to unwrapped coordinates on the EXTENDED disk; prove the narrowed phase-ordered images for adjacent pieces are disjoint; exclude closed-core/noncore collisions. All cone angular, box-membership and positive-depth requirements and the complete core/core case are now discharged. Opposite cones are disjoint.
- Coarse-region route is insufficient: the entire cReg overlaps both whole local and outside chart ranges. Exact proved witnesses are polar radii (3/16,1/16) and (3/8,1/16), with phase pair (0,0), any sign/port. This is not a counterexample to actual injection. Do not use disjointness of those complete chart ranges as an assumption or theorem.
- Embedding: isOpenEmbedding_polarBlock covers the closed normal face in the actual block. polarBlock_comp_iff identifies the remaining parametrization problem. Continuity of the produced piecewise map and relative openness at the closed core/interfaces have not been established. The analytic negative polar chart alone does not settle these points.
- OffTubesAnnulusProduced and SmoothNegProduced belong to the other worker. They were not worked on or altered. No reassignment or new dispatch was made.

REPORT.md gives theorem names, proof scope, diagnostic numbers, and exact remaining work. PLAN5.md records the route; dev/num/check_angles5.py reproduces 67584 passing angular samples. These diagnostics are not a proof. No residual field has been shown false and no actual collision has been found.

PCA2Candidate/PCA2Coords and every earlier WIP were preserved. All new modules with exit-0 receipts are frozen now; further proof work must use new files. No writes outside scope, network, subagents, Git mutation, installs or environment changes occurred. Stop here with these gaps recorded, without claiming the two-predicate theorem.

Continuation 5 checkpoint: PCA2ReadoutDef probe 084 exit 0, official 001 exit 0. ReadoutLaw states exact phase-modulo-integers recovery, WindowReadoutContinuous states continuity of the SAME map on each phase-window image. readout_fundamental_inj proves the requested formal implication. No readout existence is asserted. A possible topological obstruction on the periodic core is being checked in new modules; no accepted source was edited or rebuilt.

Continuation 5 checkpoint: PCA2ReadoutAgree probe 087 exit 0; official 001 exit 0. The actual coreLoop is continuous and equals pieceMap(coreParam t); coreLoop 1 = coreLoop 0. The zero core point belongs to both window images centered at 0 and 1. Exact real local lifts returning these phases disagree by 1. This is the required periodic identification, not a forbidden collision. The full modulo-law continuity obstruction is being checked in PCA2ReadoutLeft.

Continuation 5 checkpoint: PCA2ReadoutLeft probe 089 exit 0, official 001 exit 0. no_single_window_continuous_readout proves that ReadoutLaw and WindowReadoutContinuous cannot hold for one R, already on the actual continuous closed core. no_produced_continuous_readout specializes to chosenTube. This is a proved obstruction to the specified intermediate construction, not an A2 counterexample. Stop the real-phase single-readout branch; audit and final handoff follow.
