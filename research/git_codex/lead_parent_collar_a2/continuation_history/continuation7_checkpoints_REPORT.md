# LEAD-CX-PCOLL-A2 continuation 5 report

2026-11-14. BLOCKED on a proved inconsistency of the specified intermediate readout. The collar target is not disproved. Neither FundamentalInjectivityProduced nor EmbProduced was produced; PCA2MainS3 with only SmoothNegProduced is not proved. Original poincare_4d_topological remains INCOMPLETE.

## Official results

| Module | Exit-0 probe | Official receipt | Exit | Lines |
|---|---:|---|---:|---:|
| PCA2ReadoutDef | 084 | build/PCA2ReadoutDef-001.json | 0 | 53 |
| PCA2ReadoutAgree | 087 | build/PCA2ReadoutAgree-001.json | 0 | 76 |
| PCA2ReadoutLeft | 089 | build/PCA2ReadoutLeft-001.json | 0 | 78 |
| PCA2Audit6 | 090 | build/PCA2Audit6-001.json | 0 | 127 |

All four modules passed probes before their sole official builds. No new official failures or watchdog kills. All source hashes match both source hashes in their receipts. No exit-0 module was subsequently edited or rebuilt. PROVENANCE6.json records these checks. Earlier reports and per-module checkpoint updates are preserved in continuation_history/.

## Exact readout requirements and the obstruction

PCA2ReadoutDef:11 defines ReadoutLaw C N R as recovery of the actual normal coordinate and depth, with (R(G(q))).1.re = q.1.re + z for some integer z. This is the literal phase-modulo-integers law requested for a readout into Complex x Complex. PCA2ReadoutDef:18 defines WindowReadoutContinuous C N R as continuity of the SAME R on G(parentSide intersect phaseWindow tau) for every tau. Continuity away from those images is not required.

The new negative theorem is:

```lean
Poincare4D.ParentCollarLead.PCA2.no_single_window_continuous_readout
    {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PCA2.PieceParameters sign k) (N : ℕ) :
    ¬ ∃ R : FiniteKinkPlumbing.Space sign → ℂ × ℂ,
      PCA2.ReadoutLaw C N R ∧ PCA2.WindowReadoutContinuous C N R
```

It assumes only the displayed accepted PieceParameters and count. No junction hypothesis or residual geometric predicate is used. no_produced_continuous_readout (source/PCA2ReadoutLeft.lean:71) specializes the theorem to the actual chosenTube(hJ,sign,k,epsilon0,hpositive), with no further hypotheses.

The proof is exact. Put q(t)=((t:Complex),0). coreParam_parent puts it in the actual parent side. pieceMap_coreLoop identifies its image with the original continuous attaching core loop. coreLoop_one_eq_zero proves G(q(1))=G(q(0)). If R satisfied window-image continuity, windowReadout_core_continuous proves r(t)=(R(G(q(t)))).1.re continuous on the entire real line: near each t, q(u) is in the phase window centered at t. The modulo law gives r(t)=t+z(t) with integer z(t). Periodicity gives r(1)=r(0). Thus g(t)=r(t)-t is continuous and integer-valued with g(1)=g(0)-1. The IVT supplies the noninteger value g(0)-1/2, a contradiction.

The exact numeric seam parameters are t=0 and t=1, depth=0, normal coordinate=0. core_zero_in_two_window_images proves the same block point lies in both corresponding window images. seam_real_lifts_disagree proves local lifts recovering those parameters exactly differ by 1 at this common point. This is the mandated periodic identification, not a collision forbidden by A2. No collision away from shared endpoints is claimed.

READOUT_OBSTRUCTION6.md gives the mathematical diagnosis. The result concerns an unwrapped REAL phase in a single map together with the stated continuity. It does not forbid a circle-valued phase or a circular encoding with a different readout law.

## Status per requested item

1. Exact readout law and continuity requirement defined. readout_fundamental_inj proves that the modulo left law supplies fundamental injection. fundamentalInjectivityProduced_of_readouts packages this conditional implication for chosen outputs. A readout producer satisfying the requested continuity cannot exist, by the theorem above; none was asserted or postulated.
2. The periodic overlap is formalized and exact real local lifts disagree there. Agreement modulo integers is valid. Patching them into ONE real phase continuous on every window image is impossible, even allowing arbitrary integer choices in the left law. Other inverse-image overlap claims remain open.
3. No actual readout left law was produced; the conditional implication to FundamentalInjectivityProduced is proved. This does not supply global injection.
4. No PCA2ReadoutEmb producer exists on this branch: the needed R with the stated continuity is impossible. The previously accepted relative polar/block chart remains unchanged. EmbProduced remains open.
5. No PCA2MainS3 theorem with only SmoothNegProduced was proved. The other worker's off-tubes and smoothness definitions/results were not changed or worked on. The lead-provided reduction offTubesAnnulusProduced_of_inj cannot be used to remove a hypothesis until injection is supplied. PCA2Audit6 is complete.

A corrected route would use a phase in AddCircle 1, hence a codomain ((AddCircle 1) x Real) x Complex, or window-dependent real readouts with integer overlap transition functions. A complex circular encoding is another possible representation but requires a different left law. These corrections do not themselves prove the missing inverse overlap/ordering or openness claims. They do not change ParentCollarR2 or either frozen A2 target.

## Unchanged target theorem hypotheses

Both accepted pcollA2TargetR2_of_junctionSmall and pcollA2CertifiedTargetR2_of_junctionSmall retain exactly:

```lean
(hJ : junctionSmallTarget)
(hT : PCA2.OffTubesAnnulusProduced hJ)
(hI : PCA2.FundamentalInjectivityProduced hJ)
(hE : PCA2.EmbProduced hJ)
(hS : PCA2.SmoothNegProduced hJ)
```

Their conclusions are pcollA2TargetR2 and pcollA2CertifiedTargetR2 respectively. They remain conditional on all four Produced predicates. No claim of their joint satisfiability or an unconditional A2 solution is made here.

## Throwing audit and boundaries

PCA2Audit6 official 001 exit 0: 32 modules, 389 declarations, 278 theorem declarations including generated ones, constant closure 43658. It throws on unknown constants, disallowed owned declarations, unsafe/partial closure declarations, and every axiom outside propext, Quot.sound, Classical.choice. It also rejects the superseded UniformAssemblyAvailable from proof closure. Both statement freezes, previous input manifests, and FROZEN_INPUTS6.sha256 verify. Exact consumers check the unchanged certified/noncertified conditionals and the new obstruction statement.

All writes stayed inside scope. No subagents, network, Git mutation, installs, environment/toolchain/configuration edits or dependency rebuilds. Accepted/frozen modules, excluded evidence and all WIP were preserved. The single-real-phase readout branch stops on the proved obstruction. HANDOFF.md gives the continuation point; no questions or approvals are pending.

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
