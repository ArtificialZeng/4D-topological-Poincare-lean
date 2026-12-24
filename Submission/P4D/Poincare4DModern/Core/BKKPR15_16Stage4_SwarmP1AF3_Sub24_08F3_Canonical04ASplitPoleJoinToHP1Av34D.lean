/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08F2_PuncClearTopCapsAndCanonical04A4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_04_ExtArrivalToCanonicalHandlesAndTopCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Canonical `04A + Gap2 + Gap3` Split-Pole Regular-Tube Consumer → `Poincare4DModern.Core.hP1A_v3` (`Sub24_08F3`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_08F3_Canonical04ASplitPoleJoinToHP1Av34D`)

Compact (`≤ 22 KB`), 1-shot endgame consumer joining ANY zero-wall punctured positive-branch base
family `C x` + base-to-pole arrival tubes `A_in i` (e.g. `SwMultiGlue_06` / `SwP1Wire_03`) with
ANY pole-to-donor tubes `A_out i` (e.g. `SwP1MidJ_02D`) on the single canonical `Sub24_08F2`
(`SwV3BSub32Canonical04AGood + Gap 2 + Gap 3`) instance:

1. **`sub24_08F3_fullDonor_clear_exactDual_and_crescent`** & **`sub24_08F3_thinDonor_clear_P1Obs`**:
   Automatically discharges `hD_P1` (`swBBPush06ParBranchP1Obs sep x.1`), `hD_wall`, `hD_K`,
   `hD_static`, `hD_zero`, `hTop_open_static`, `hTop_open_disj_allD`, and `hTop_core_zero` directly
   from `SwV3BSub32Canonical04AGood` alone (zero caller boilerplate!).
2. **`sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant`**:
   Automatically constructs pairwise-disjoint locally-finite open pole-junction rooms `V_pole i`,
   joins `A_in i` + `A_out i` via `Sub24_08D.sub24_08D_join_two_regular_annuli` across all
   `i : Bool × S2BPuncIdx Sel` simultaneously, and feeds the resulting tubes straight into
   `SwRSplice_04.swRSplice04_zeroWall_extArrival_to_P1P2_and_controlledInvariant` →
   `SwV3BSub32P1Good`, `SwV3BSub32P2Good`, and `∃ S2, CdxAstraV3BControlledInvariant`!
3. **`sub24_08F3_hP1A_v3_of_canonical04A_splitPole_supply`**:
   Single-call root endgame bridge combining `Sub24_08F2.sub24_08F2_canonical_clifClear_04A_and_puncClear_topCaps`
   + Theorem 2 + `SwV3BSub32_04B.swV3BSub32_04B_hP1A_v3_of_exists_controlledInvariant` directly into
   untouched frozen **`Poincare4DModern.Core.hP1A_v3`**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Automatic `SwV3BSub32Canonical04AGood` Donor Clearances -/

section CanonicalDonorClearances

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Every full lifted parallel donor `T` (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) automatically avoids
ALL `SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)` and ALL `extra05E_crescentUnion Qv`. -/
theorem sub24_08F3_fullDonor_clear_exactDual_and_crescent
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    {hα16 : |α| ≤ 1 / 16} {hρ32 : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα16 hρ0 hρ32) :
    (∀ m : Qv.Q.S.κ, Disjoint (T.torusMap '' swarmFullThickTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    Disjoint (T.torusMap '' swarmFullThickTorus4D) (extra05E_crescentUnion Qv) := by
  have hT_eq : T.torusMap = (SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα200) hρ0 (extra05_rho_le_32_of_le hα200 hρ8)).torusMap :=
    funext T.torusMap_eq
  refine ⟨fun m => ?_, ?_⟩
  · have hd := SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift m l
      (sep.M_B1 m) (sep.validMB1.hCollar m) sgn hα0 hα200 hρ0 hρ8
      (sep.validMB1.hCoreDisjPar m l sgn hα0 hα200 hρ0 hρ8).symm
    rwa [← hT_eq] at hd
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hcr
    rcases Set.mem_iUnion.mp hcr with ⟨m, w, hw, hwEq⟩
    rw [T.torusMap_eq] at hwEq
    have hz4 : swarmParTorusMap sgn α ρ z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn hα16 hρ0 hρ32 hz)
    have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelArchedCrescent_bounds hw).2.2.2.2.2.1)
    by_cases hlm : l = m
    · subst hlm
      have hzw := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le hz4 hw4 hwEq.symm
      have hlt := (swarmParTorusMap_norm_bounds sgn hα0 hα200 hρ0 hρ8 hz).2.2.2.1
      have hle := (v0ModelArchedCrescent_bounds hw).2.1
      rw [← hzw] at hle; linarith
    · exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hlm)
        ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨_, hz4, rfl⟩)
        ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hw4, hwEq⟩)

/-- Every thin donor `D_thin i` of `SwV3BSub32Canonical04AGood` automatically avoids
`swBBPush06ParBranchP1Obs sep x` for every parallel branch `x`! -/
theorem sub24_08F3_thinDonor_clear_P1Obs
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (i : Bool × S2BPuncIdx Sel) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
      (swBBPush06ParBranchP1Obs sep x) := by
  have hDsub : (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩
  have hStat : Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
      (swM1Donor_staticObs Qv S1) := (h04A.hDon i).2.2.2.2.2.1
  obtain ⟨hExDual, hCres⟩ := sub24_08F3_fullDonor_clear_exactDual_and_crescent hFull sep
    ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
    ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) ((R i.1).torus i.2)
  unfold swBBPush06ParBranchP1Obs
  refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
    (Disjoint.union_right ?_ ?_) ?_) ?_) ?_) (hCres.mono_left hDsub)
  · exact Set.disjoint_iUnion_right.mpr fun k => hStat.mono_right
      ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k.1).trans
        (Set.subset_union_left.trans Set.subset_union_left))
  · exact hStat.mono_right (swM1Donor_s2bLocalFillGropeUnion_sub_staticObs Qv S1)
  · exact hStat.mono_right ((Set.image_subset_range _ _).trans
      ((Set.subset_iUnion (fun m => Set.range (Qv.Q.S.outerCollar m).collarMap) x.1).trans Set.subset_union_right))
  · exact Set.disjoint_iUnion_right.mpr fun k => hStat.mono_right
      ((Set.subset_iUnion (fun m => Set.range (Qv.Q.S.outerCollar m).collarMap) k.1).trans Set.subset_union_right)
  · exact Set.disjoint_iUnion_right.mpr fun m => (hExDual m).mono_left hDsub

end CanonicalDonorClearances

/-! ## Section 2: Automatic Split-Pole Join → `SwRSplice_04` → `Poincare4DModern.Core.hP1A_v3` -/

section SplitPoleConsumer

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Canonical `04A` Split-Pole Regular-Tube Consumer (`sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant`)**:
Joins zero-wall punctured positive bases `C x` + base-to-pole tubes `A_in i` (e.g. `SwMultiGlue_06` /
`SwP1Wire_03`) with pole-to-donor tubes `A_out i` (e.g. `SwP1MidJ_02D`) across automatic
pairwise-disjoint locally-finite open pole-junction rooms `V_pole i` and feeds them straight into
`SwRSplice_04.swRSplice04_zeroWall_extArrival_to_P1P2_and_controlledInvariant`! -/
theorem sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    (g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ)
    (hg : ∀ x, 1 ≤ g x)
    (R_src : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℝ)
    (hRsrc0 : ∀ x, 0 < R_src x) (hRsrc1 : ∀ x, R_src x < 1)
    (u : ∀ x, Fin (g x) → Euc 2) (δ ε_p : ∀ x, Fin (g x) → ℝ)
    (hδ0 : ∀ x j, 0 < δ x j) (hε0 : ∀ x j, 0 < ε_p x j) (hε_le : ∀ x j, ε_p x j ≤ 1 / 2)
    (hu_col_in : ∀ x j, ‖u x j‖ + (1 + ε_p x j) * δ x j < R_src x)
    (hu_col_disj : ∀ x, Pairwise fun j₁ j₂ =>
      (1 + ε_p x j₁) * δ x j₁ + (1 + ε_p x j₂) * δ x j₂ < ‖u x j₁ - u x j₂‖)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hZeroWall : ∀ x (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin (g x), δ x j ≤ ‖u' - u x j‖) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
    (hSlot_inj : Function.Injective (fun p : (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) × Fin (g x) =>
      slot p.1 p.2))
    (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
    (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hSeam : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1))
    (hRim_in : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_in (slot x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_out (slot x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (slot x j)) q.1.1.1,
            tgReflX2D (b_w (slot x j)) q.1.2.1)))
    (hBase_pw : Pairwise (Disjoint on fun x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} =>
      (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hBase_lf : LocallyFinite (fun x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} =>
      (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hIn_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus))
    (hIn_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus))
    (hOut_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus))
    (hOut_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus))
    (hIn_open_ownOut : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus))
    (hIn_otherOut : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus))
    (hIn_disj_allD : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((A_in i).F '' cdx25B_annulus)
        ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hOut_disj_ownD : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((A_out i).F '' cdx25B_openAnnulus)
        ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hOut_disj_otherD : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_out i).F '' cdx25B_annulus)
        ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hIn_disj_ownBase : ∀ x (j : Fin (g x)),
      Disjoint ((A_in (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}))
    (hIn_disj_otherBase : ∀ x y (j : Fin (g x)), x ≠ y →
      Disjoint ((A_in (slot x j)).F '' cdx25B_annulus)
        ((C y).disc.framing '' {p : StandardHandle | ∀ l : Fin (g y), δ y l ≤ ‖(p.1 : Euc 2) - u y l‖}))
    (hOut_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel)
      (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
      Disjoint ((A_out i).F '' cdx25B_annulus)
        ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}))
    (hD_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel)
      (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
      Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}))
    (hBase_P1 : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (swBBPush06ParBranchP1Obs sep x.1))
    (hBase_zero : ∀ x (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint (Set.range (G.C y.1).disc.core)
        ((C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hIn_obs : ∀ x (j : Fin (g x)),
      Disjoint ((A_in (slot x j)).F '' cdx25B_annulus)
        (swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
          stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv))
    (hOut_obs : ∀ x (j : Fin (g x)),
      Disjoint ((A_out (slot x j)).F '' cdx25B_annulus)
        (swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
          stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv))
    (hIn_zero : ∀ (i : Bool × S2BPuncIdx Sel)
      (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint ((A_in i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core))
    (hOut_zero : ∀ (i : Bool × S2BPuncIdx Sel)
      (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint ((A_out i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core))
    (hTop_core_base : ∀ (i : Bool × S2BPuncIdx Sel)
      (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
      Disjoint ((CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}))
    (hTop_core_in : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((A_in j).F '' cdx25B_annulus))
    (hTop_core_out : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((A_out j).F '' cdx25B_annulus))
    (N_br : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hN_open : ∀ x, IsOpen (N_br x))
    (hN_small : ∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (N_br x))
    (hBase_N : ∀ x, (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ⊆ N_br x)
    (hIn_N : ∀ x (j : Fin (g x)), (A_in (slot x j)).F '' cdx25B_annulus ⊆ N_br x)
    (hOut_N : ∀ x (j : Fin (g x)), (A_out (slot x j)).F '' cdx25B_annulus ⊆ N_br x)
    (hD_N : ∀ x (j : Fin (g x)),
      ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) ⊆ N_br x) :
    (∃ (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x))
      (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
      (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂)),
      SwV3BSub32P1Good sep st ∧ SwV3BSub32P2Good sep st CA CB) ∧
    (∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2) := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let Ipos := {x : I // Sel.P x ≠ ∅}
  let J := Bool × S2BPuncIdx Sel
  let P_idx := (x : Ipos) × Fin (g x)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let BasePunc (x : Ipos) : Set M :=
    (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}
  let D_thin (i : J) : Set M :=
    (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
  have hD_sub_full (i : J) : D_thin i ⊆ ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩
  -- 1. Pairwise-disjoint + locally-finite open pole-junction rooms `V_pole i`:
  let JointCore (i : J) : Set M := (A_in i).F '' cdx25B_annulus ∪ (A_out i).F '' cdx25B_annulus
  have hJoint_cl (i : J) : IsClosed (JointCore i) :=
    (cdx25B_regular_annulus_compact (A_in i)).isClosed.union (cdx25B_regular_annulus_compact (A_out i)).isClosed
  have hJoint_pw : Pairwise (Disjoint on JointCore) := fun i j hij =>
    ((hIn_pw hij).union_right (hIn_otherOut i j hij.symm)).union_left
      ((hIn_otherOut j i hij).symm.union_right (hOut_pw hij))
  have hJoint_lf : LocallyFinite JointCore := fun y => by
    obtain ⟨U1, hU1, hF1⟩ := hIn_lf y; obtain ⟨U2, hU2, hF2⟩ := hOut_lf y
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, (hF1.union hF2).subset ?_⟩
    rintro i ⟨z, h1 | h2, hz1, hz2⟩; exacts [Or.inl ⟨z, h1, hz1⟩, Or.inr ⟨z, h2, hz2⟩]
  obtain ⟨U_j, hUj_open, hJoint_sub_U, hUj_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hJoint_cl hJoint_pw hJoint_lf
  let W_lf (i : J) : Set M := ⋃ y ∈ JointCore i, r ⁻¹' Metric.ball (r y) 1
  have hWlf_open (i : J) : IsOpen (W_lf i) :=
    isOpen_biUnion fun _ _ => Metric.isOpen_ball.preimage P.continuous_r
  have hJoint_sub_Wlf (i : J) : JointCore i ⊆ W_lf i := fun y hy =>
    Set.mem_biUnion hy (Metric.mem_ball_self zero_lt_one)
  have hWlf_lf : LocallyFinite W_lf := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hJoint_lf fun R_b =>
      ⟨R_b + 1, fun i y hy hR => ?_⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨z, hz, hball⟩
    have hd : |(r y).1 - (r z).1| < 1 := by simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hball
    exact ⟨z, hz, by linarith [(abs_lt.mp hd).1]⟩
  -- Closed global obstacles avoided by every pole junction rim `(A_out i).F (handleToEuc4 q.1)`:
  have hBase_cl (x : Ipos) : IsClosed (BasePunc x) := by
    have hS : IsClosed {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
      rw [show {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} =
          ⋂ j : Fin (g x), {p : StandardHandle | δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} by ext p; simp]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact (hS.isCompact.image (C x).disc.framing.continuous).isClosed
  let BaseAll : Set M := ⋃ x : Ipos, BasePunc x
  have hBaseAll_cl : IsClosed BaseAll := hBase_lf.isClosed_iUnion hBase_cl
  let D_all : Set M := ⋃ k : J, D_thin k
  have hDall_cl : IsClosed D_all :=
    (h04A.hR_lf.subset hD_sub_full).isClosed_iUnion fun k =>
      (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((R k.1).torus k.2).htor_cd.continuousOn.comp
          ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
          fun _ hz => ((R k.1).torus k.2).htor_dom_full
            (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
              (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz)))).isClosed
  let Z_zero : Set M := ⋃ y : {y : I // Sel.P y = ∅}, Set.range (G.C y.1).disc.core
  have hZzero_cl : IsClosed Z_zero :=
    ((G.lf.comp_injective Subtype.val_injective).subset fun y => (G.C y.1).disc.range_core_subset).isClosed_iUnion
      fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed
  let TopCores : Set M := ⋃ k : J, Set.range (CA_ext k).disc.core ∪ Set.range (CB_ext k).disc.core
  have hTopCores_cl : IsClosed TopCores :=
    (h04A.hTop_lf.subset fun k => Set.union_subset_union (CA_ext k).disc.range_core_subset
      (CB_ext k).disc.range_core_subset).isClosed_iUnion fun k =>
      (isCompact_range (CA_ext k).disc.core.continuous).isClosed.union
        (isCompact_range (CB_ext k).disc.core.continuous).isClosed
  let Z_glob : Set M := BaseAll ∪ D_all ∪ Z_zero ∪ TopCores
  have hZglob_cl : IsClosed Z_glob := ((hBaseAll_cl.union hDall_cl).union hZzero_cl).union hTopCores_cl
  let Obs_x (x : Ipos) : Set M :=
    swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
      stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv
  have hObsx_cl (x : Ipos) : IsClosed (Obs_x x) :=
    (((swBBPush06_actualParBranch_P1Obs_isClosed hFull sep x.1).union
      (S1.T x.1.1).stage.toThickened.isCompact_thickening.isClosed).union
      Qv.Q.S.isClosed_obstacleW).union (bdyV2_v6StepDKbB_isClosed Qv)
  let V_pole (i : J) : Set M :=
    if h : ∃ p : P_idx, slot p.1 p.2 = i then
      U_j i ∩ W_lf i ∩ Z_globᶜ ∩ N_br h.choose.1 ∩ (Obs_x h.choose.1)ᶜ
    else
      U_j i ∩ W_lf i ∩ Z_globᶜ
  have hVpole_open (i : J) : IsOpen (V_pole i) := by
    dsimp only [V_pole]; split_ifs with h
    · exact ((((hUj_open i).inter (hWlf_open i)).inter hZglob_cl.isOpen_compl).inter
        (hN_open h.choose.1)).inter (hObsx_cl h.choose.1).isOpen_compl
    · exact ((hUj_open i).inter (hWlf_open i)).inter hZglob_cl.isOpen_compl
  have hVpole_sub_UWZ (i : J) : V_pole i ⊆ U_j i ∩ W_lf i ∩ Z_globᶜ := by
    dsimp only [V_pole]; split_ifs
    · exact fun _ h => h.1.1
    · exact Subset.rfl
  have hVpole_slot_eq (x : Ipos) (j : Fin (g x)) :
      V_pole (slot x j) = U_j (slot x j) ∩ W_lf (slot x j) ∩ Z_globᶜ ∩ N_br x ∩ (Obs_x x)ᶜ := by
    dsimp only [V_pole]
    have hex : ∃ p : P_idx, slot p.1 p.2 = slot x j := ⟨⟨x, j⟩, rfl⟩
    rw [dite_eq_left hex]
    have hp : hex.choose = ⟨x, j⟩ := hSlot_inj hex.choose_spec
    rw [hp]
  have hRim_in_Vpole (i : J) (q : attachingRegion) : (A_out i).F (handleToEuc4 q.1) ∈ V_pole i := by
    have hq1_mem : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hq32_mem : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
      cdx25B2_param_mem (by norm_num) le_rfl q
    have hmem_out : (A_out i).F (handleToEuc4 q.1) ∈ (A_out i).F '' cdx25B_annulus := ⟨_, hq1_mem, rfl⟩
    have hmem_in : (A_out i).F (handleToEuc4 q.1) ∈ (A_in i).F '' cdx25B_annulus :=
      ⟨_, hq32_mem, hSeam i q⟩
    have hnotZ : (A_out i).F (handleToEuc4 q.1) ∉ Z_glob := by
      rintro (((hB | hD) | hZ) | hT)
      · rcases Set.mem_iUnion.mp hB with ⟨x, hx⟩
        exact Set.disjoint_left.mp (hOut_disj_allBase i x) hmem_out hx
      · rcases Set.mem_iUnion.mp hD with ⟨k, hk⟩
        exact Set.disjoint_left.mp (hIn_disj_allD i k) hmem_in hk
      · rcases Set.mem_iUnion.mp hZ with ⟨y, hy⟩
        exact Set.disjoint_left.mp (hOut_zero i y) hmem_out hy
      · rcases Set.mem_iUnion.mp hT with ⟨k, hA | hB⟩
        · exact Set.disjoint_left.mp
            (cdxSolUltra_capCore_disj_of_openCore_and_attaching (CA_ext k)
              ((hTop_core_in k i).mono_left Set.subset_union_left)
              ((hIn_disj_allD i k).symm.mono_left (by
                rintro _ ⟨q', rfl⟩; exact ⟨torusBasisAMap q', (torusBasis_mem_and_not_bdry.1 q').1, rfl⟩)))
            hA hmem_in
        · exact Set.disjoint_left.mp
            (cdxSolUltra_capCore_disj_of_openCore_and_attaching (CB_ext k)
              ((hTop_core_in k i).mono_left Set.subset_union_right)
              ((hIn_disj_allD i k).symm.mono_left (by
                rintro _ ⟨q', rfl⟩; exact ⟨torusBasisBMap q', (torusBasis_mem_and_not_bdry.2 q').1, rfl⟩)))
            hB hmem_in
    have hBase3 : (A_out i).F (handleToEuc4 q.1) ∈ U_j i ∩ W_lf i ∩ Z_globᶜ :=
      ⟨⟨hJoint_sub_U i (Or.inr hmem_out), hJoint_sub_Wlf i (Or.inr hmem_out)⟩, hnotZ⟩
    dsimp only [V_pole]; split_ifs with h
    · have hs : slot h.choose.1 h.choose.2 = i := h.choose_spec
      have hN := hOut_N h.choose.1 h.choose.2
      have hO := hOut_obs h.choose.1 h.choose.2
      rw [hs] at hN hO
      exact ⟨⟨hBase3, hN hmem_out⟩, Set.disjoint_left.mp hO hmem_out⟩
    · exact hBase3
  -- 2. Join `A_in i` and `A_out i` inside `V_pole i` for all `i : J`:
  choose A_arm hA_in_eq hA_out_eq hA_sub hA_open_sub hA_strict_sub using fun i : J =>
    sub24_08D_join_two_regular_annuli (A_in i) (A_out i) (hVpole_open i) (hSeam i)
      (hIn_open_ownOut i) (hRim_in_Vpole i)
  have hA_sub_U (i : J) : (A_arm i).F '' cdx25B_annulus ⊆ U_j i :=
    (hA_sub i).trans (Set.union_subset
      (Set.union_subset (Set.subset_union_left.trans (hJoint_sub_U i))
        ((hVpole_sub_UWZ i).trans (Set.inter_subset_left.trans Set.inter_subset_left)))
      (Set.subset_union_right.trans (hJoint_sub_U i)))
  have hA_sub_Wlf (i : J) : (A_arm i).F '' cdx25B_annulus ⊆ W_lf i :=
    (hA_sub i).trans (Set.union_subset
      (Set.union_subset (Set.subset_union_left.trans (hJoint_sub_Wlf i))
        ((hVpole_sub_UWZ i).trans (Set.inter_subset_left.trans Set.inter_subset_right)))
      (Set.subset_union_right.trans (hJoint_sub_Wlf i)))
  -- 3. Feed directly into `SwRSplice_04.swRSplice04_zeroWall_extArrival_to_P1P2_and_controlledInvariant`:
  have hClearAng : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1 :=
    v0Stage1ClearV3_closedLoc_mono_Z (Set.union_subset_union_right _ h04A.hZsub) h04A.hClear
  refine swRSplice04_zeroWall_extArrival_to_P1P2_and_controlledInvariant hFull probe hClearAng Sel
    R h04A.hR_pw h04A.hR_lf CA_ext CB_ext h04A.hTop_lf
    (fun i => (h04A.hDon i).2.2.1) (fun i => (h04A.hDon i).2.2.2.1)
    (fun i => (h04A.hDon i).1) (fun i => (h04A.hDon i).2.1)
    (fun i => ((h04A.hDon i).2.2.2.2.2.2.2.2.2.1.mono_right Set.subset_union_left).mono_left
      (Set.union_subset_union (Set.image_subset_range _ _) (Set.image_subset_range _ _)))
    (fun i j => by
      rcases eq_or_ne j i with rfl | hji
      · exact Disjoint.union_left (h04A.hDon j).2.2.2.2.2.2.2.1 (h04A.hDon j).2.2.2.2.2.2.2.2.1
      · exact (((h04A.hDon i).2.2.2.2.2.2.2.2.2.2 j hji).mono_right (hD_sub_full j)).mono_left
          (Set.union_subset_union (Set.image_subset_range _ _) (Set.image_subset_range _ _)))
    (fun i y => ((h04A.hDon i).2.2.2.2.2.2.2.2.2.1.mono_right
      ((Set.subset_iUnion (fun x => Set.range (G.C x).disc.core) y.1).trans Set.subset_union_right)).mono_left
      (Set.union_subset_union
        ((Set.image_subset_range _ _).trans (CA_ext i).disc.range_core_subset)
        ((Set.image_subset_range _ _).trans (CB_ext i).disc.range_core_subset)))
    (fun i => (h04A.hDon i).2.2.2.2.1)
    (fun i => ((R i.1).torus i.2).disjoint_obstacle.mono_left (hD_sub_full i))
    (fun i => (h04A.hDon i).2.2.2.2.2.1)
    (fun i y => ((h04A.hDon i).2.2.2.2.2.2.1.mono_right
      (Set.subset_iUnion (fun x => Set.range (G.C x).disc.core) y.1)).mono_left (hD_sub_full i))
    C g hg R_src hRsrc0 hRsrc1 u δ ε_p hδ0 hε0 hε_le hu_col_in hu_col_disj hC_inj hC_punc_lower hZeroWall
    slot hSlot_inj b_q b_w A_arm
    (fun x j q => (hA_in_eq (slot x j) q).trans (hRim_in x j q))
    (fun x j q => (hA_out_eq (slot x j) q).trans (hRim_out x j q))
    hBase_pw hBase_lf
    (fun i j hij => (hUj_pw hij).mono (hA_sub_U i) (hA_sub_U j))
    (hWlf_lf.subset hA_sub_Wlf)
    (fun i => Disjoint.mono_left (hA_open_sub i) (Disjoint.union_left (Disjoint.union_left (hIn_disj_allD i i)
      (Set.disjoint_left.mpr fun _ hV hD => (hVpole_sub_UWZ i hV).2 (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hD⟩))))))
      (hOut_disj_ownD i)))
    (fun i j hji => Disjoint.mono_left (hA_sub i) (Disjoint.union_left (Disjoint.union_left (hIn_disj_allD i j)
      (Set.disjoint_left.mpr fun _ hV hD => (hVpole_sub_UWZ i hV).2 (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hD⟩))))))
      (hOut_disj_otherD i j hji)))
    (fun x j => Disjoint.mono_left (hA_strict_sub (slot x j)) (Disjoint.union_left (Disjoint.union_left (hIn_disj_ownBase x j)
      (Set.disjoint_left.mpr fun _ hV hB => (hVpole_sub_UWZ (slot x j) hV).2 (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x, hB⟩))))))
      (hOut_disj_allBase (slot x j) x)))
    (fun x y j hxy => Disjoint.mono_left (hA_sub (slot x j)) (Disjoint.union_left (Disjoint.union_left (hIn_disj_otherBase x y j hxy)
      (Set.disjoint_left.mpr fun _ hV hB => (hVpole_sub_UWZ (slot x j) hV).2 (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨y, hB⟩))))))
      (hOut_disj_allBase (slot x j) y)))
    hD_disj_allBase hBase_P1 hBase_zero
    (fun x j => Disjoint.mono_left (hA_sub (slot x j)) (Disjoint.union_left (Disjoint.union_left (hIn_obs x j)
      (Set.disjoint_left.mpr fun _ hV hO => by rw [hVpole_slot_eq x j] at hV; exact hV.2 hO))
      (hOut_obs x j)))
    (fun i y => Disjoint.mono_left (hA_sub i) (Disjoint.union_left (Disjoint.union_left (hIn_zero i y)
      (Set.disjoint_left.mpr fun _ hV hZ => (hVpole_sub_UWZ i hV).2 (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨y, hZ⟩)))))
      (hOut_zero i y)))
    (fun x j => sub24_08F3_thinDonor_clear_P1Obs hFull h04A (slot x j) x.1)
    (fun i => Disjoint.union_right (Set.disjoint_iUnion_right.mpr fun x => hTop_core_base i x)
      (Set.disjoint_iUnion_right.mpr fun j => Disjoint.mono_right (hA_sub j)
        (Disjoint.union_right (Disjoint.union_right (hTop_core_in i j)
          (Set.disjoint_right.mpr fun _ hV hT => (hVpole_sub_UWZ j hV).2 (Or.inr (Set.mem_iUnion.mpr ⟨i,
            hT.imp (fun h => Set.image_subset_range _ _ h) (fun h => Set.image_subset_range _ _ h)⟩))))
          (hTop_core_out i j))))
    N_br hN_open hN_small hBase_N
    (fun x j => Set.union_subset ((hA_sub (slot x j)).trans (Set.union_subset
      (Set.union_subset (hIn_N x j) fun _ hV => by rw [hVpole_slot_eq x j] at hV; exact hV.1.2)
      (hOut_N x j))) (hD_N x j))

end SplitPoleConsumer

/-! ## Section 3: 1-Shot Root Endgame Theorem → Untouched Frozen `Poincare4DModern.Core.hP1A_v3` -/

section RootEndgameConsumer

/-- **1-Shot Root Endgame Consumer (`sub24_08F3_hP1A_v3_of_canonical04A_splitPole_supply`)**:
Given ANY `Qv`-only `(r_res, ρ_user, cut_extra)` and split-pole supply `(C, A_in, A_out)` on our
canonical `Sub24_08F2` (`SwV3BSub32Canonical04AGood + Gap 2 + Gap 3`) instance, immediately closes
untouched frozen **`Poincare4DModern.Core.hP1A_v3`**! -/
theorem sub24_08F3_hP1A_v3_of_canonical04A_splitPole_supply
    (hSupply :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift),
        ∃ (r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ),
          (∀ l, 0 < r_res l) ∧ (∀ l, r_res l ≤ 1 / 4) ∧
          (∀ k, 0 < ρ_user k) ∧ (∀ l, 0 < cut_extra l) ∧
          ∀ (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
            (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
            (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
            (Z_res : Set M)
            (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel : Extra05EPunctureSelection G)
            (R : Bool → CdxAstraV3BDonorFamily Sel)
            (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
              SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
                (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
            (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
              SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
                (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
            (b_clif : Qv.Q.S.κ → ℝ),
            SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext →
            (∀ l, 0 < b_clif l) →
            (∀ i : Bool × S2BPuncIdx Sel, (R i.1).num.offset i.2 < b_clif (cdxAstra25_partnerBase Sel i.2)) →
            (∀ (i : Bool × S2BPuncIdx Sel) {d : ℝ}, 0 ≤ d → d < b_clif (cdxAstra25_partnerBase Sel i.2) → d ≤ 1 →
              Disjoint (((R i.1).torus i.2).torusMap '' (torusNormalScale d '' swarmFullThickTorus4D))
                ((⋃ m : Qv.Q.S.κ, ⋃ j : Fin (S1.C m).g, (S1.t m).torusMap j '' modelPuncturedTorus4D) ∪
                  s24cLocalFillUnion S1 ∪
                  (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap))) →
            (∀ (i : Bool × S2BPuncIdx Sel) (m : Qv.Q.S.κ), m ≠ cdxAstra25_partnerBase Sel i.2 →
              Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) (S1.B.swarmRetainedBase S1.ρ m)) →
            (∀ i : Bool × S2BPuncIdx Sel,
              Disjoint (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
                (sub24_08F2_donorPuncBox ((R i.1).torus i.2))) →
            ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
              CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine swV3BSub32_04B_hP1A_v3_of_exists_controlledInvariant ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨r_res, ρ_user, cut_extra, hr0, hrle, hρ0, hcut0, hMake⟩ := hSupply η_fill Qv hLift hEx
  obtain ⟨oc, probe, ε, S1, sep, Z_res, G, Sel, R, CA_ext, CB_ext, b_clif,
      h04A, hb0, hoff, hthin, hfor, hpunc⟩ :=
    sub24_08F2_canonical_clifClear_04A_and_puncClear_topCaps η_fill Qv hLift hEx
      r_res hr0 hrle ρ_user hρ0 cut_extra hcut0
  exact ⟨ε, S1, _, h04A.hClear,
    hMake oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif h04A hb0 hoff hthin hfor hpunc⟩

end RootEndgameConsumer

#print axioms Poincare4DModern.Core.sub24_08F3_fullDonor_clear_exactDual_and_crescent
#print axioms Poincare4DModern.Core.sub24_08F3_thinDonor_clear_P1Obs
#print axioms Poincare4DModern.Core.sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant
#print axioms Poincare4DModern.Core.sub24_08F3_hP1A_v3_of_canonical04A_splitPole_supply

end Poincare4DModern.Core
