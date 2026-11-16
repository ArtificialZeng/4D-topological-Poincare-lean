# HANDOFF — LEAD-CX-PCOLL-A2 continuation 7

2026-11-16. PARTIAL: global injection and embedding remain open. The earlier run was interrupted by the lead at a checkpoint, not failed. This restart completed new actual image tests and the cumulative audit. No questions pending. Claude leads; original poincare_4d_topological is INCOMPLETE.

## New modules and official exits

All official 001 exits are 0; probes passed first:

- PCA2ReadoutLocalRegion, probe 103: actual local branch avoids every outside-inclusion value, using strict realization radii below portRadius.
- PCA2ReadoutOutside, probe 104: exact outsidePolarReadout on the extended disk, actual local A3 inverse families, and injection within a common inverse domain.
- PCA2CutoffOrder, probe 106: smoothTransition(x)<=2x and jCut(eta,X)<=4(eta-X)/eta.
- PCA2MainS4, probe 107: finished the interrupted owner composite; injection and embedding remain explicit hypotheses.
- PCA2ConeOrder, probe 109: lambda(norm zeta)<=epsilon/4, regularized-depth excess<=epsilon/4, cutoff perturbation<=(eta-X)/16, positive zero-weight phase ordering.
- PCA2ConeLocalTest, probe 110: actual positive-sign cone/local exclusion for either cone when its blend weight is zero; no extra port-membership hypothesis.
- PCA2Audit8, probe 111: 43 modules, 498 declarations, 357 theorem declarations, closure 43838, exactly propext/Quot.sound/Classical.choice. Unknown constants throw. Superseded UniformAssemblyAvailable is absent from closure.

No new official failures or watchdog kills. Sources match receipt hashes. Accepted inverse/lift WIP modules were checked but not edited or rebuilt. Every new module is <=300 lines. FROZEN_INPUTS8.sha256 and PROVENANCE8.json pin these results. Audit8 covers the interrupted accepted WIP; no Audit7 receipt is asserted.

## Status of the requested three items

1. fundamentalInjectivityProduced_holds is NOT proved. Local/outside separation and positive zero-weight cone/local exclusion are genuine new cross-piece tests. Outside inverse families are local; they are not a single globally certified inverse. No global pieceMap preimage is chosen.
2. embProduced_holds is NOT proved. The accepted width-1/2 window lift and window_openEmbedding_of_readout are correct, but actual continuity, inverse continuity through interfaces/core, and relative openness remain open.
3. PCA2MainS5 with only hJ,hT,hS is NOT proved. Both accepted A2 targets retain all four Produced predicates. PCA2MainS4 was completed as the explicit owner composite below.

## Exact target hypothesis lists

Accepted pcollA2TargetR2_of_junctionSmall and pcollA2CertifiedTargetR2_of_junctionSmall:

```lean
(hJ : junctionSmallTarget)
(hT : PCA2.OffTubesAnnulusProduced hJ)
(hI : PCA2.FundamentalInjectivityProduced hJ)
(hE : PCA2.EmbProduced hJ)
(hS : PCA2.SmoothNegProduced hJ)
```

Completed PCA2MainS4 theorems pcollA2TargetR2_of_inj_emb_smooth_and_offTubesReduction and pcollA2CertifiedTargetR2_of_inj_emb_smooth_and_offTubesReduction:

```lean
(hJ : junctionSmallTarget)
(hTI : PCA2.FundamentalInjectivityProduced hJ → PCA2.OffTubesAnnulusProduced hJ)
(hI : PCA2.FundamentalInjectivityProduced hJ)
(hE : PCA2.EmbProduced hJ)
(hS : PCA2.SmoothNegProduced hJ)
```

The respective conclusions are pcollA2TargetR2 and pcollA2CertifiedTargetR2. No injection or embedding producer is hidden in these statements. Joint satisfiability of the remaining hypotheses is not established here.

## Exact mathematical block

- Outside global selection: outsidePolarReadout recovers outsideF exactly, but the A3 inverse only has a left law on its U. Need uniqueness across different inverse domains on norm zeta < delta+epsilon. The older parentCoord_injOn covers norm zeta < delta only. Do not apply it to the extended annulus without a new proof.
- Adjacent cone tests: active blend and negative-sign cone/local ordering remain, as do cone/outside candidate-domain selection and uniqueness. An invFunOn extension has no inverse law off its certified image. Whole cReg/local/outside chart ranges overlap and cannot be used as disjoint sets.
- Core versus noncore: boundary excludes negative depth from a core value, but zero-depth extended-annular exclusion is still needed inside the injection proof. Off-tubes and negative smoothness remain the other worker's allocation; their definitions were untouched.
- Embedding: the finite piecewise map and the indexed lifts need actual continuity and relative open-image proofs through interfaces and the closed core. The polar/block chart alone does not supply those properties for the full parametrization.

READOUT_SELECTION8.md gives the remaining image tests and a possible outside polar monotonicity route (not proved). PLAN8.md records the restart plan. check_gamma8.py is diagnostic only: max near-endpoint ratio .7685199699404814 over 33024 samples; sampled first-half derivative extrema are of order 1e-9 at t=0. No actual away-from-endpoint collision was found or claimed; no field was shown false.

REPORT.md gives theorem scope and receipts. Earlier reports and all checkpoint updates are in continuation_history/; all failed probes/WIP are preserved. No writes outside scope, network, subagents, Git mutation, installs or environment changes occurred. Stop with the above proof gaps recorded; do not report the requested three-hypothesis theorem or the original Poincare theorem as proved.

Continuation 8 checkpoint: all six requested library facts were checked by probe 115 (exit 0). PCA2OutsideCase9 probe 119 and official 001 exit 0 packages the actual outside equality reduction. Inclusion injectivity gives parentCoord equality; the polar readout gives outsideF equality. outside_piece_inj_of_gamma proves full outside injection under the explicit planar strip hypothesis OutsideGammaInjective. That hypothesis is NOT proved or assumed in a final producer; it identifies the remaining inference in item 2.

Continuation 8 checkpoints: PCA2CoreCase9 probe 120, official 001 exit 0 proves exact core local/outside formulas, full core/local exclusion for both signs including the extended annulus, and zero/negative-depth exclusion. PCA2OutsideBox9 probe 121, official 001 exit 0 proves admissible angles/radii and port membership on the outside half of each actual junction box. These supply the hypotheses for the common-box cone/outside proof in PCA2NearOutside9.

Continuation 8 checkpoint: PCA2RadialCase9 probe 123, official 001 exit 0 proves radial_midpoint_ne at every sigma>0 and d>0; the concrete values sigma=1/8 and depths 0,1/4096,1/2048 refute affinity. This disproves only the proposed affine-depth shortcut, not the collar target or any collision case. The common-box cone/outside and full core/local cases have passed probes; the final case split is being packaged with its still-open families explicit.

Continuation 8 checkpoint: PCA2NearOutside9 probe 124, official 001 exit 0 proves the exact block outside-to-cdisk agreement in the outside half-box, common_box_cone_outside_eq via the two-sided certificate, and cone_outside_near_ne on fundamental phases for both signs/ports. The outside phase is correctly shifted by jLift at the left port. No unproved inverse-domain selection is used in this common-box case. The far cone/outside case remains open.

Continuation 8 checkpoint: PCA2CasesRemaining9 probe 125, official 001 exit 0 defines exactly four still-open families on chosenTube outputs only: core versus nonlocal noncore, cone/local outside the proved positive zero-weight regime, far cone/outside, and the full outside diagonal. outsideDiagonal_of_gamma supplies the outside family from OutsideGammaInjective. RemainingInjectionCases is a Prop-valued input, not a produced proof or a new axiom; its fields are not asserted to hold.

Continuation 8 checkpoint: PCA2InjFinal probe 127, official 001 exit 0. fundamentalInjectivityProduced_of_remaining_cases assembles all ordered phase/core cases under hJ and RemainingInjectionCases hJ. coreOther_of_zero_annulus supplies the negative-depth part of core_other from boundary, leaving only the zero-depth annulus. The requested hJ-only fundamentalInjectivityProduced_holds remains UNPROVED. No embedding work was performed in this run.
