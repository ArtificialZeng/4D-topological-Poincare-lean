# LEAD-CX-PCOLL-A2 continuation 7 report

2026-11-16. PARTIAL. The earlier 2026-11-14 run was interrupted by the lead at a checkpoint, not failed. This restart preserved every accepted object and completed additional inverse/region lemmas and the cumulative audit. Global FundamentalInjectivityProduced and EmbProduced remain open. The requested PCA2MainS5 result from only junctionSmallTarget, OffTubesAnnulusProduced and SmoothNegProduced is NOT proved. Original poincare_4d_topological is INCOMPLETE.

## New official receipts

| Module | Exit-0 probe | Official receipt | Exit | Scope |
|---|---:|---|---:|---|
| PCA2ReadoutLocalRegion | 103 | build/PCA2ReadoutLocalRegion-001.json | 0 | Actual local/outside separation |
| PCA2ReadoutOutside | 104 | build/PCA2ReadoutOutside-001.json | 0 | Outside polar coordinate recovery and local inverse families |
| PCA2CutoffOrder | 106 | build/PCA2CutoffOrder-001.json | 0 | Quantitative smooth cutoff estimates |
| PCA2MainS4 | 107 | build/PCA2MainS4-001.json | 0 | Completed interrupted owner composite, still conditional |
| PCA2ConeOrder | 109 | build/PCA2ConeOrder-001.json | 0 | Actual depth-excess bound and positive zero-weight phase ordering |
| PCA2ConeLocalTest | 110 | build/PCA2ConeLocalTest-001.json | 0 | Actual positive zero-weight cone/local exclusion |
| PCA2Audit8 | 111 | build/PCA2Audit8-001.json | 0 | Cumulative throwing audit |

Each new module passed a probe before its sole official build. No new official failed builds or watchdog kills. All seven current sources match both source hashes in their receipts, and all modules are <=300 lines. Accepted PCA2ReadoutAngles, PCA2ReadoutPieces, PCA2ReadoutInj, PCA2WindowLift and PCA2EmbWindow were checked against their existing receipts and were not edited or rebuilt. PROVENANCE8.json records these checks.

## What is proved

PCA2ReadoutLocalRegion strengthens the actual local interval estimate to a strict port margin, for both signs and at all parent depths including zero. local_base_strict gives |sigma|<gap; local_realization_norms_lt puts both realization radii below portRadius. local_point_ne_outside and pieceMap_local_ne_outside exclude every outside-inclusion point from the actual local branch. This is an actual image test, not disjointness of complete chart ranges.

PCA2ReadoutOutside defines outsidePolarReadout, reading true depth from the normal norm, base point after removing the tube center, and normal angle through argAt(pi/2). outsidePolarReadout_left proves it recovers exactly outsideF on the full extended outside strip of any actual parent point. The argument bound and positive normal radius are discharged from the preparation. OutsideInverse and outsideAmbientReadout are the accepted A3 inverse families chosen before evaluating an image point. outsideAmbientReadout_left is a genuine local left inverse; same_outside_inverse_domain_inj handles two points in one such domain. No inverse of the whole pieceMap is chosen. Global uniqueness between different inverse domains remains unproved.

PCA2CutoffOrder proves smoothTransition(x)<=2x for x>=0 and jCut(eta,X)<=4(eta-X)/eta on 0<=X<=eta. The proof uses the frozen cutoff definition and exp inequalities, with no extra assumption about its slope.

PCA2ConeOrder proves the sharper actual profile estimate lambda(norm zeta)<=epsilon/4, then 0<=regularizedDepth-trueDepth<=epsilon/4. cutGap_le_edge bounds the cutoff perturbation by (eta-X)/16 using the produced epsilon<=eta/16. positive_zero_weight_order places the recovered positive radial phase strictly on the cone side when the blend weight is zero.

PCA2ConeLocalTest upgrades this last scalar estimate to an actual block-level separation theorem. positive_zero_weight_cone_ne_local handles either cone of a positive-sign tube, with no extra port-membership input. If the cone value is on the outside port side, the new local/outside theorem applies; otherwise local realization norms recover the positive phase and contradict the local interval. The active blend and negative-sign cases are not claimed.

The accepted per-window lift has width 1/2 (radius 1/4), and window_openEmbedding_of_readout remains available. Its continuity and open-image inputs for the entire actual map are not proved by the new lemmas above.

## Exact remaining goals

No global readout with an image-based classifier and ReadoutLaw has been produced. The following remain:

1. Global inverse/uniqueness on the EXTENDED outside strip, across distinct OutsideInverse domains. The accepted parentCoord_injOn has transverse radius delta, not delta+epsilon. Local A3 inverse domains alone do not justify global injection.
2. Active-blend and negative-sign cone/local ordering; cone/outside overlap uniqueness and candidate-domain selection. A total certificate inverse has a left law only on its certified image, so it cannot be used as a test without checking that domain.
3. Core/noncore exclusion at depth zero in the extended annulus. The accepted boundary law handles negative depth; the core inverse alone does not settle the annulus.
4. Continuity of the actual finite piecewise map and of its window lifts across all interfaces and the closed core, and relative openness of the full window images. No EmbProduced producer is asserted.

READOUT_SELECTION8.md states these tests in terms of the actual inverse coordinates and gives a possible outside monotonic-coordinate argument. check_gamma8.py supplies only finite diagnostics: 33024 near-endpoint samples give max norm(gamma(t,u)-gamma(0,u))/|t|=.7685199699404814. First-half derivative signs were sampled, with endpoint finite-difference extrema of order 1e-9. None of this proves the global signs or injection. No genuine away-from-endpoint collision was found or certified.

## Exact final target hypotheses

The accepted pcollA2TargetR2_of_junctionSmall and pcollA2CertifiedTargetR2_of_junctionSmall still require exactly:

```lean
(hJ : junctionSmallTarget)
(hT : PCA2.OffTubesAnnulusProduced hJ)
(hI : PCA2.FundamentalInjectivityProduced hJ)
(hE : PCA2.EmbProduced hJ)
(hS : PCA2.SmoothNegProduced hJ)
```

Their conclusions remain pcollA2TargetR2 and pcollA2CertifiedTargetR2, respectively. Their joint residual hypotheses are not established here. No weaker frozen target was substituted.

The interrupted PCA2MainS4 module is now compiled. Its theorems pcollA2TargetR2_of_inj_emb_smooth_and_offTubesReduction and pcollA2CertifiedTargetR2_of_inj_emb_smooth_and_offTubesReduction have exactly:

```lean
(hJ : junctionSmallTarget)
(hTI : PCA2.FundamentalInjectivityProduced hJ → PCA2.OffTubesAnnulusProduced hJ)
(hI : PCA2.FundamentalInjectivityProduced hJ)
(hE : PCA2.EmbProduced hJ)
(hS : PCA2.SmoothNegProduced hJ)
```

This lets the reduction's owner substitute its offTubesAnnulusProduced_of_inj theorem. It is not the requested three-hypothesis MainS5, and still requires injection and embedding explicitly. No off-tubes or negative smoothness definition/result was changed or worked on.

## Cumulative audit and boundaries

PCA2Audit8 official 001 exit 0: 43 modules, 498 declarations, 357 theorem declarations including generated ones, constant closure 43838. Only propext, Quot.sound and Classical.choice occur as axioms. The audit throws on unknown constants, disallowed owned declarations, unsafe/partial closure declarations and other axioms. It rejects the superseded UniformAssemblyAvailable from closure. Both statement freezes, prior input manifests and FROZEN_INPUTS8.sha256 verify. Audit8 covers every accepted inverse/lift WIP module from the interrupted run as well as all new proof modules; no Audit7 receipt is claimed.

All writes remained inside the allocated scope. No network, subagents, Git mutation, installs, environment/toolchain/configuration edits or dependency rebuilds. Exit-0 and other frozen files were not edited or rebuilt. Failed probes and WIP are preserved. HANDOFF.md records the precise mathematical block. The original Poincare theorem is neither completed nor claimed as completed.

Continuation 8 checkpoint: all six requested library facts were checked by probe 115 (exit 0). PCA2OutsideCase9 probe 119 and official 001 exit 0 packages the actual outside equality reduction. Inclusion injectivity gives parentCoord equality; the polar readout gives outsideF equality. outside_piece_inj_of_gamma proves full outside injection under the explicit planar strip hypothesis OutsideGammaInjective. That hypothesis is NOT proved or assumed in a final producer; it identifies the remaining inference in item 2.

Continuation 8 checkpoints: PCA2CoreCase9 probe 120, official 001 exit 0 proves exact core local/outside formulas, full core/local exclusion for both signs including the extended annulus, and zero/negative-depth exclusion. PCA2OutsideBox9 probe 121, official 001 exit 0 proves admissible angles/radii and port membership on the outside half of each actual junction box. These supply the hypotheses for the common-box cone/outside proof in PCA2NearOutside9.

Continuation 8 checkpoint: PCA2RadialCase9 probe 123, official 001 exit 0 proves radial_midpoint_ne at every sigma>0 and d>0; the concrete values sigma=1/8 and depths 0,1/4096,1/2048 refute affinity. This disproves only the proposed affine-depth shortcut, not the collar target or any collision case. The common-box cone/outside and full core/local cases have passed probes; the final case split is being packaged with its still-open families explicit.

Continuation 8 checkpoint: PCA2NearOutside9 probe 124, official 001 exit 0 proves the exact block outside-to-cdisk agreement in the outside half-box, common_box_cone_outside_eq via the two-sided certificate, and cone_outside_near_ne on fundamental phases for both signs/ports. The outside phase is correctly shifted by jLift at the left port. No unproved inverse-domain selection is used in this common-box case. The far cone/outside case remains open.

Continuation 8 checkpoint: PCA2CasesRemaining9 probe 125, official 001 exit 0 defines exactly four still-open families on chosenTube outputs only: core versus nonlocal noncore, cone/local outside the proved positive zero-weight regime, far cone/outside, and the full outside diagonal. outsideDiagonal_of_gamma supplies the outside family from OutsideGammaInjective. RemainingInjectionCases is a Prop-valued input, not a produced proof or a new axiom; its fields are not asserted to hold.

Continuation 8 checkpoint: PCA2InjFinal probe 127, official 001 exit 0. fundamentalInjectivityProduced_of_remaining_cases assembles all ordered phase/core cases under hJ and RemainingInjectionCases hJ. coreOther_of_zero_annulus supplies the negative-depth part of core_other from boundary, leaving only the zero-depth annulus. The requested hJ-only fundamentalInjectivityProduced_holds remains UNPROVED. No embedding work was performed in this run.
