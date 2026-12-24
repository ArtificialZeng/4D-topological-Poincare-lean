import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01_SecondSphereFactory4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub3.1` V2 — Unconditional Closure Against `V0CanonicalInv2V2`
(`BKKPR15_16Stage4_SwarmP1AF3_V0_01C_Sub31V2Close4D`)

Unconditionally closes the authoritative V2 `Sub3.1` leaf:
- `swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraCore_uncond :`
  `P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraCorePred`
- `swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraFull_uncond :`
  `P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraFullPred`

via `v0_exists_secondSphere_one` (`V0_01_SecondSphereFactory4D`), passing the closed foreign
4D retained-base union `⋃ l ≠ m, S1.B.swarmRetainedBase S1.ρ l` as `Z_extra_m` (cleared from
`exactNeckAndSlab Qv m` by `W.hRetBase_clear_foreignNeckSlab` and from `(W.M_B m).disc.core` by
`W.hRetBase_clear_MB`).

Also exports the direct end-to-end reductions substituting closed `Sub3.1_V2` into `V0_01B`:
- `swarmP1AF3_V0_sub3_v2_extraCore_of_23` / `swarmP1AF3_V0_sub3_v2_extraFull_of_23`
- `swarmP1AF3_V0_hP1A_v3_of_sub2_sub32_sub33_extraCore` / `_extraFull`

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section V0Sub31V2Closure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- The union of all foreign Stage-1 retained 4D bases `S1.B.swarmRetainedBase S1.ρ l` (`l ≠ m`)
is closed in `M` (locally finite union of compact images of closed handle subsets). -/
lemma v0_isClosed_foreignRetBase
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (m : Qv.Q.S.κ) :
    IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ m}, S1.B.swarmRetainedBase S1.ρ l.1) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hlf : LocallyFinite (fun l : {l : Qv.Q.S.κ // l ≠ m} => S1.B.swarmRetainedBase S1.ρ l.1) :=
    (S1.B.N_lf.comp_injective Subtype.val_injective).subset fun l =>
      S1.B.swarmRetainedBase_sub S1.ρ l.1
  refine hlf.isClosed_iUnion fun l => ?_
  let A : Set StandardHandle :=
    {p : StandardHandle | ∀ j : Fin (S1.C l.1).g, (S1.δ l.1).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l.1).u j‖}
  have hA_cl : IsClosed A := by
    have hEq : A = ⋂ j : Fin (S1.C l.1).g,
        {p : StandardHandle | (S1.δ l.1).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l.1).u j‖} := by
      ext p; simp [A]
    rw [hEq]
    exact isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
  have hcont : ContinuousOn
      (fun p : StandardHandle => (S1.B.base l.1).F (S1.ρ l.1) (handleToEuc4 p)) A :=
    ((S1.B.base l.1).chartOK (S1.ρ l.1)).2.1.continuousOn.comp
      (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).continuousOn
      fun p hp => ((S1.B.base l.1).chartOK (S1.ρ l.1)).2.2.2.1 ⟨p, hp, rfl⟩
  have hImg : S1.B.swarmRetainedBase S1.ρ l.1 =
      (fun p : StandardHandle => (S1.B.base l.1).F (S1.ρ l.1) (handleToEuc4 p)) '' A := by
    ext x
    change (∃ y, (∃ p : StandardHandle, p ∈ A ∧ handleToEuc4 p = y) ∧
        (S1.B.base l.1).F (S1.ρ l.1) y = x) ↔
      ∃ p ∈ A, (S1.B.base l.1).F (S1.ρ l.1) (handleToEuc4 p) = x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
  rw [hImg]
  exact (hA_cl.isCompact.image_of_continuousOn hcont).isClosed

/-- **UNCONDITIONAL CLOSURE OF AUTHORITATIVE V2 `Sub3.1` (`ExtraCore`)**:
closes `P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraCorePred` directly against
`V0CanonicalInv2V2` (`V0Round1WitnessV2`), delivering foreign 4D retained-base disjointness
`hDisj_foreignBase` alongside all exact-neck, Stage-1 torus, Stage-2 body, collar, and
unique transverse Whitney hit certificates. -/
theorem swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraCore_uncond :
    P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraCorePred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx S1 hTorNS _ S2_r1 W
  have hEach (m : Qv.Q.S.κ) :=
    v0_exists_secondSphere_one Qv hLift hEx.cornerChart_imgBall_pairwise_disjoint S1 hTorNS S2_r1
      W.M_B W.validMB W.hTor_clear_exact W.hS2Body_clear_exact m
      (⋃ l : {l : Qv.Q.S.κ // l ≠ m}, S1.B.swarmRetainedBase S1.ρ l.1)
      (v0_isClosed_foreignRetBase S1 m)
      (disjoint_iUnion_right.mpr fun l => (W.hRetBase_clear_MB m l.1).symm)
      (disjoint_iUnion_right.mpr fun l => (W.hRetBase_clear_foreignNeckSlab m l.1 l.2.symm).symm)
  choose sph x_hit hBij hSmall hTor hForW hS2 hNS hCol hForBase hxO hxI hxR hHitE hHitB hHitU hTr
    using hEach
  exact ⟨{
    sphere := sph
    hBij := hBij
    hSmall := hSmall
    hDisj_tor := hTor
    hDisj_foreignWhitney := hForW
    hDisj_s2Body := hS2
    hDisj_neckSlab := hNS
    hDisj_collar := hCol
    u_hit := fun _ => swarmContractionHitPole
    x_hit := x_hit
    hx_open := hxO
    hx_inner := hxI
    hx_retained := hxR
    hHit_eq := hHitE
    hHit_mem_base := hHitB
    hHit_unique := hHitU
    hHit_transv := hTr
    hDisj_foreignBase := fun m l hml =>
      (hForBase m).mono_right (Set.subset_iUnion
        (fun j : {j : Qv.Q.S.κ // j ≠ m} => S1.B.swarmRetainedBase S1.ρ j.1) ⟨l, hml.symm⟩)
  }⟩

/-- **UNCONDITIONAL CLOSURE OF AUTHORITATIVE V2 `Sub3.1` (`ExtraFull`)**:
directly closes the `P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraFullPred` leaf
of `Frontier_Swarm_V9`! -/
theorem swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraFull_uncond :
    P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraFullPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull S1 hTorNS hKind S2_r1 W
  exact swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraCore_uncond η_fill Qv hLift
    hFull.toExtraCore S1 hTorNS hKind S2_r1 W

/-- **2-Sublemma V2 Reduction for `Sub3` (`ExtraCore`, `V0CanonicalInv2V2`)**:
substitutes unconditionally closed `Sub3.1_V2` + `Sub3.4_v2`. -/
theorem swarmP1AF3_V0_sub3_v2_extraCore_of_23
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraCorePred)
    (h3 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 SwarmP1AStage3ExtraCorePred) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraCorePred V0CanonicalInv2V2 :=
  swarmP1AF3_V0_sub3_of_v2_123_v2
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraCore_uncond h2 h3

/-- **2-Sublemma V2 Reduction for `Sub3` (`ExtraFull`, `V0CanonicalInv2V2`)**:
substitutes unconditionally closed `Sub3.1_V2` + `Sub3.4_v2`. -/
theorem swarmP1AF3_V0_sub3_v2_extraFull_of_23
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraFullPred)
    (h3 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 SwarmP1AStage3ExtraFullPred) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2 :=
  swarmP1AF3_V0_sub3_of_v2_123_v2
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraFull_uncond h2 h3

/-- **End-to-End `hP1A_v3` Reduction (`ExtraCore`, `Sub3.1_V2` + `Sub3.4_v2` CLOSED)**. -/
theorem swarmP1AF3_V0_hP1A_v3_of_sub2_sub32_sub33_extraCore
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraCorePred V0CanonicalInv2V2)
    (h32 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraCorePred)
    (h33 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 SwarmP1AStage3ExtraCorePred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_v2_extraCore hSub2
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraCore_uncond h32 h33

/-- **End-to-End `hP1A_v3` Reduction (`ExtraFull`, `Sub3.1_V2` + `Sub3.4_v2` CLOSED)**. -/
theorem swarmP1AF3_V0_hP1A_v3_of_sub2_sub32_sub33_extraFull
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2)
    (h32 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraFullPred)
    (h33 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 SwarmP1AStage3ExtraFullPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_v2_extraFull hSub2
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraFull_uncond h32 h33

end V0Sub31V2Closure

#print axioms v0_isClosed_foreignRetBase
#print axioms swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraCore_uncond
#print axioms swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraFull_uncond
#print axioms swarmP1AF3_V0_sub3_v2_extraCore_of_23
#print axioms swarmP1AF3_V0_sub3_v2_extraFull_of_23
#print axioms swarmP1AF3_V0_hP1A_v3_of_sub2_sub32_sub33_extraCore
#print axioms swarmP1AF3_V0_hP1A_v3_of_sub2_sub32_sub33_extraFull

end Poincare4DModern.Core
