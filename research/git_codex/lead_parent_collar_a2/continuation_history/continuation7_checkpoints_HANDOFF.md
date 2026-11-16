# HANDOFF — LEAD-CX-PCOLL-A2 continuation 5

2026-11-14. BLOCKED: the specified ONE real-phase readout plus continuity on every phase-window image is formally impossible. Stop this branch. This is not a counterexample to ParentCollarR2 or either A2 target. Claude remains lead; original poincare_4d_topological is INCOMPLETE.

## Exact certified obstruction

```lean
Poincare4D.ParentCollarLead.PCA2.no_single_window_continuous_readout
    {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PCA2.PieceParameters sign k) (N : ℕ) :
    ¬ ∃ R : FiniteKinkPlumbing.Space sign → ℂ × ℂ,
      PCA2.ReadoutLaw C N R ∧ PCA2.WindowReadoutContinuous C N R
```

Only C and N are explicit hypotheses; no junction or residual geometric predicate is used. no_produced_continuous_readout specializes it to the actual chosenTube under hJ. ReadoutLaw is the literal requested normal/depth recovery and real phase equal to q.1.re plus an integer. WindowReadoutContinuous is continuity of the SAME R on every actual phase-window image, with no assumption outside those images.

The exact core parameters t=0 and t=1, depth=0, normal=0, give the same block point. The core loop is continuous, and the window-image continuity condition makes r(t)=(R(G(q(t)))).1.re continuous. The left law makes r(t)-t integer-valued, but its values at 1 and 0 differ by -1. IVT forces the forbidden value m-1/2. This rules out even a globally chosen real representative with arbitrary integer adjustments. Local real lifts at the two seam windows differ by 1; they must agree modulo integers, rather than as real numbers. These are allowed periodic identifications, not forbidden collisions.

## Status and official exits

- PCA2ReadoutDef: exact requirements and conditional implication from a modulo readout law to fundamental injection. Probe 084; official 001 exit 0; 53 lines. No readout producer asserted.
- PCA2ReadoutAgree: actual continuous core trace; exact periodic overlap and disagreement of real local lifts. Probe 087; official 001 exit 0; 76 lines.
- PCA2ReadoutLeft: general IVT obstruction, window-continuity composition proof, and nonexistence of the requested readout for actual preparations. Probe 089; official 001 exit 0; 78 lines.
- PCA2ReadoutEmb and PCA2MainS3: not produced. FundamentalInjectivityProduced and EmbProduced remain open. The prescribed readout intermediate cannot supply them.
- PCA2Audit6: probe 090; official 001 exit 0; 127 lines. 32 modules, 389 declarations, 278 theorem declarations, closure 43658, only propext/Quot.sound/Classical.choice. Unknown constants throw; obsolete UniformAssemblyAvailable is absent from closure.

All four new source hashes match their official receipts; no watchdog kills or new official failed builds. No accepted module was edited or rebuilt. Frozen hashes verify. FROZEN_INPUTS6.sha256 pins new proof inputs; PROVENANCE6.json records receipts.

## Final A2 hypothesis lists remain unchanged

Both pcollA2TargetR2_of_junctionSmall and pcollA2CertifiedTargetR2_of_junctionSmall still require:

```lean
(hJ : junctionSmallTarget)
(hT : PCA2.OffTubesAnnulusProduced hJ)
(hI : PCA2.FundamentalInjectivityProduced hJ)
(hE : PCA2.EmbProduced hJ)
(hS : PCA2.SmoothNegProduced hJ)
```

The conclusions are pcollA2TargetR2 and pcollA2CertifiedTargetR2. Neither the one-residual theorem nor unconditional A2 is proved. The other worker's offTubesAnnulusProduced_of_inj reduction cannot be applied without a supplied injection theorem; no off-tubes or negative smoothness work was performed here and their definitions remain unchanged.

## Continuation point

A consistent replacement is a circle-valued phase, with readout into ((AddCircle 1) x Real) x Complex, or window-dependent real lifts whose transition functions are integers. Circular encoding inside a complex coordinate also requires a different left law. These modifications preserve the final collar target but do not automatically settle inverse agreement, global injection or relative openness. No away-from-endpoint collision was found or asserted. This is a route correction for the lead, not a new task allocation.

REPORT.md has exact theorem scope and status. READOUT_OBSTRUCTION6.md explains the contradiction. PLAN6.md was written before Lean work. Earlier reports/checkpoint updates and every failed probe/WIP are preserved in continuation_history/ and dev/probe/. No writes outside scope, network, subagents, Git mutation, installs or environment changes occurred. Stop here with the proved obstruction recorded; no questions pending.

Continuation 6 checkpoint: PCA2WindowLift probe 093 and official 001 exit 0. phaseWindow has radius 1/4 and length 1/2. Indexed windowLift is invariant under integer phase shifts, is locally continuous on each translated branch, and recovers the exact phase on the window. windowReadout_left derives a true window left inverse from the discontinuous ReadoutLaw. No global continuous real readout is used; the actual readout producer and its piecewise selection are still open.

Continuation 6 checkpoint: PCA2ReadoutAngles probe 095 and official 001 exit 0. Both phases of the corrected local realization are in fixed argument windows, for either sign and every actual parent point in the extended disk. Negative base-phase bounds use the PL graph and the accepted depth perturbation estimate; no additional angle hypothesis is assumed. Local/cone inverse formulas are being checked in PCA2ReadoutPieces.

Continuation 6 checkpoint: PCA2EmbWindow probe 096 and official 001 exit 0. A continuous window-dependent readout on the actual image, together with continuity of the window map and ReadoutLaw, gives IsEmbedding. Open image then gives IsOpenEmbedding. These are explicit conditional lemmas; actual continuity/openness and a global readout producer are not asserted.

Continuation 6 checkpoint: PCA2ReadoutPieces probe 098 and official 001 exit 0. localAmbientReadout is an explicit left inverse of the actual corrected local realization on every parent point, using radial inverse, argAt and accepted cornerQ. same_local_inj proves actual local-piece injection on the full extended disk for both signs. conePolarReadout uses only the junction certificate inverse on its parent box; coneAmbientReadout_left recovers phaseReduce q. No preimage of global pieceMap is chosen. A global inverse-selection test and the outside piece remain open.

Continuation 6 checkpoint: PCA2ReadoutInj probe 100 and official 001 exit 0. coreBlockReadout inverts the original attaching torus and uses AddCircle.equivIco for the normalized phase; its left law on all core points is phaseReduce q. actual_local_inj removes depth side conditions using actual branch membership. FundamentalInjectivityProduced remains open: the outside inverse and global inverse-selection/overlap tests are not supplied. Diagnostic check_readout7 sampled 14784 used-cone values; the recovered local phase stayed on the cone side of the local cutoff (max excess 1.11e-16). This is finite evidence, not a proof or identification of a chosen preparation.

Continuation 7 checkpoint (2026-11-16): PCA2ReadoutLocalRegion probe 103, official 001 exit 0. negative_base_strict/local_base_strict give a strict port margin on the actual local phase interval, and local_realization_norms_lt puts both radii below portRadius. pieceMap_local_ne_outside excludes every outside-chart value for the actual local branch, including boundary depth. This is an actual cross-piece test; no full-chart disjointness is assumed. Global outside inversion and the adjacent cone tests remain open.

Continuation 7 checkpoint: PCA2ReadoutOutside probe 104, official 001 exit 0. outsidePolarReadout recovers the exact outsideF coordinates on every actual parent outside point, with argument-window estimates proved on the extended disk. OutsideInverse and outsideAmbientReadout are actual local inverse families from pcollA3OutsideTarget_holds, with same_outside_inverse_domain_inj. A single global inverse on the full outside strip, and overlap uniqueness between these domains, remain open. No preimage of global pieceMap is chosen.

Continuation 7 checkpoint: PCA2CutoffOrder probe 106, official 001 exit 0. Proved smoothTransition x <= 2*x for x >= 0 and jCut eta X <= 4*(eta-X)/eta on 0<=X<=eta. These are exact estimates for the frozen cutoff, with no added assumptions or axioms. Their use in actual cone phase ordering is being checked in PCA2ConeOrder.

Continuation 7 checkpoint: interrupted PCA2MainS4 has now been completed: fresh probe 107 exit 0, official 001 exit 0. It is the owner composite with hJ, hTI (injection implies annular off-tubes), hI, hE, hS as explicit inputs, for both A2 conclusions. It is not the requested three-hypothesis MainS5, and does not claim to produce injection or embedding.

Continuation 7 checkpoint: PCA2ConeOrder probe 109, official 001 exit 0. parent_profile_le gives lambda(norm zeta)<=epsilon/4 and parent_regDepth_gap bounds the regularized-depth excess by epsilon/4. cutGap_le_edge bounds the actual cutoff perturbation by (eta-X)/16. positive_zero_weight_order proves positive-sign recovered radial phase stays on the cone side when blend weight is zero. The corresponding block-level exclusion is being checked in PCA2ConeLocalTest; active blend and negative-sign ordering are not asserted.

Continuation 7 checkpoint: PCA2ConeLocalTest probe 110, official 001 exit 0. positive_zero_weight_cone_ne_local is a block-level exclusion for either cone of a positive-sign tube when its blend weight is zero. It treats outside port values by the new strict local/outside test, and inside port values by realization norms and the recovered positive local phase. Active blend and negative-sign cone/local cases remain open.
