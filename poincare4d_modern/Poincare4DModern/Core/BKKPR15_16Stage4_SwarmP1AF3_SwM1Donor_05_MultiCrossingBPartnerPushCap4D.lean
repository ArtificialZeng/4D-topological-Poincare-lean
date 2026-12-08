/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_04_OffsetContactChartAndTubeDocking4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_06_SimultaneousCleanChordTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_04A_GuidedTubeSlideAndRot4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_16_ExpandedSourceLocalFullFrames4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_03_MultiCrossingV3BAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_06_ActualBranch2DCoreToV3BBase4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01A1_DisjointBallsAndBands4D

/-!
# Path Alpha `V3B` Multi-Crossing B-Partner Source-Local Pre-Wall Push Cap (`SwM1Donor_05`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_05_MultiCrossingBPartnerPushCap4D`)

Compact (`≤ 22 KB`), zero-overlap completion of `SwM1Donor_04` + `SwAlphaBody_06` + `SwV3BGlue_04A`
+ `CdxSolV3B_16` + `Sub24Seal_03` + `SwBBPush_06`:
1. **`swM1Donor05_P1Obs_union_v6_sub_s2bZ`**:
   Unconditional subset inclusion `swBBPush06ParBranchP1Obs sep x ∪ v6StepDKbB Qv ∪ stage3WhitneyObstacle ∪ range (s2bParBdry x).map ⊆ s2bZopen Qv S1 ∪ s2bZcore sep y` for ALL `x, y`.
2. **`swM1Donor05_dockTube_slide_diffeo`** & **`swM1Donor05_preTip_docking_avoid_closed`**:
   Lifts any `SwM1Donor_04` sine-detour docking tube `(U_dock, F_dock, δ)` via `SwV3BGlue_04A` into an arbitrarily thin compactly-supported global `SmoothDiffeo4D M` avoiding any closed set disjoint from the 1D docking arc.
3. **`swM1Donor05_cleanOffset_avoid_finite_and_point`**:
   Selects a clean offset `α_end ∈ (0, min (α_y / 2) α_cap) \ F_extra` avoiding both Stage-1 B-offsets (`w_end = 0`) and any fixed point `m₀` (self-hit safe!) on the docking arc.
4. **`swM1Donor05_multiCrossing_BPartner_sourceLocal_preWall_cap`**:
   Produces ONE single `D : SmoothCap4D (s2bParBdry x)` simultaneously pushing ALL `Fin m` B-partner crossings on branch `x` (self-hit, A-partner, and native-collar safe!) to clean-offset pre-wall centers `swCaseAAltRealWallChart Qv (l_y i) (arcsin(-(8 * α_end i))) (θ₀ i) e ![r_dock i, 0, 0, 0]`, with `HasControlDiameter r (extra05E_r1BodyRadius η_fill)`, `swBBPush06ParBranchP1Obs`/`v6StepDKbB`-clear supports, and full `OpenD2` 2D core `v6StepDKbB`-clearance!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Universal P₁-Obstacle Subset & Thin Docking-Tube Diffeomorphism Lift -/

section ObstaclesAndDockLift

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Unconditional obstacle inclusion: for EVERY pair of parallel branches `(x, y)` (both `x.1 = y.1`
and `x.1 ≠ y.1`), ALL 6 `swBBPush06ParBranchP1Obs sep x` obstacles, `v6StepDKbB Qv`,
`stage3WhitneyObstacle`, and `range (s2bParBdry x).map` lie inside `s2bZopen Qv S1 ∪ s2bZcore sep y`. -/
theorem swM1Donor05_P1Obs_union_v6_sub_s2bZ
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    swBBPush06ParBranchP1Obs sep x ∪ v6StepDKbB Qv ∪
      stage3WhitneyObstacle P Qv.Q.S.F' ∪
      Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x).map ⊆
    s2bZopen Qv S1 ∪ s2bZcore sep y := by
  intro m hm
  rcases hm with ((hP1 | hv6) | hW) | hBdy
  · rcases hP1 with ((((hForS1 | hLoc) | hOwnCol) | hForCol) | hMB1) | hCres
    · rcases Set.mem_iUnion.mp hForS1 with ⟨l, hl⟩
      exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l.1, hl⟩)))
    · rcases Set.mem_iUnion.mp hLoc with ⟨⟨k₂, j₂⟩, hmj⟩
      dsimp only at hmj
      refine Or.inr (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k₂, Set.mem_iUnion.mpr ⟨j₂, ?_⟩⟩))))
      cases hk_loc : S1.kind k₂ j₂ with
      | parallelTorus => simp only [hk_loc] at hmj; exact hmj
      | localFill _ fill _ _ _ _ _ _ =>
        simp only [hk_loc] at hmj
        exact ((union_subset fill.hGA_sub fill.hGB_sub).trans
          (Set.image_mono (Set.image_mono fun q hq => hq.1.le))) hmj
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨x.1, hOwnCol⟩))))))
    · rcases Set.mem_iUnion.mp hForCol with ⟨l, hl⟩
      rcases s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 l.1 hl with hHalf | hRet
      · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l.1, hHalf⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l.1, (S1.stage1_thickening_eq l.1).symm ▸ Or.inl hRet⟩)))
    · rcases Set.mem_iUnion.mp hMB1 with ⟨l, hl⟩
      exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inr hl⟩))
    · exact Or.inl (Or.inr hCres)
  · rcases Set.mem_iUnion.mp hv6 with ⟨l, hl⟩
    exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inr hl⟩)))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hW)))))
  · rcases x with ⟨kx, ⟨jx | jx, hpx⟩⟩
    · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨kx, (S1.T kx).stage.toThickened.basisA_subset jx hBdy⟩)))
    · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨kx, (S1.T kx).stage.toThickened.basisB_subset jx hBdy⟩)))

private lemma swM1Donor05_isCompact_slideBox {a b r_s r_out : ℝ} :
    IsCompact {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} := by
  let S_p : Set (Euc 2 × Euc 2) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm '' Set.pi Set.univ (fun i : Fin 2 =>
      match i with | ⟨0, _⟩ => Set.Icc a b | ⟨1, _⟩ => Set.Icc (-r_s) r_s)) ×ˢ
    Metric.closedBall (0 : Euc 2) r_out
  have hEq : {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} =
      euc2ProdToEuc4 '' S_p := by
    ext z; constructor
    · rintro ⟨h0, h1, hw⟩
      refine ⟨euc4ToEuc2Prod z, ⟨⟨fun i => (euc4ToEuc2Prod z).1 i, fun i _ => ?_, by ext i; rfl⟩,
        mem_closedBall_zero_iff.mpr hw⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      fin_cases i; exact h0; exact h1
    · rintro ⟨⟨u, w⟩, ⟨⟨v, hv, rfl⟩, hw⟩, rfl⟩
      exact ⟨hv 0 (mem_univ _), hv 1 (mem_univ _),
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hw⟩
  rw [hEq]
  exact (((isCompact_univ_pi fun i => by fin_cases i; exact isCompact_Icc; exact isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).prod (isCompact_closedBall _ _)).image
      euc2ProdToEuc4CLM.continuous

omit [SecondCountableTopology M] in
/-- Lifts ANY `SwM1Donor_04` docking chart `(U_dock, F_dock, δ)` at arbitrary thickness `η ∈ (0, δ / 2]`
into a compactly-supported global `SmoothDiffeo4D M` `Φ_dock` rigidly transporting `![0,0,0,0] ↦ ![1,0,0,0]`. -/
theorem swM1Donor05_dockTube_slide_diffeo
    {δ η : ℝ} (_hδ0 : 0 < δ) (hη0 : 0 < η) (hη_le : η ≤ δ / 2)
    {F_dock : Euc4 → M}
    (hU_open : IsOpen {z : Euc4 | z 0 ∈ Set.Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ})
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_dock
      {z : Euc4 | z 0 ∈ Set.Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ})
    (hF_bij : ∀ z ∈ {z : Euc4 | z 0 ∈ Set.Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_dock z) ∘ F_dock) z))
    (hF_inj : Set.InjOn F_dock
      {z : Euc4 | z 0 ∈ Set.Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ}) :
    let U_dock : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ}
    let K_box : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Icc (-(η / 2)) (1 + η / 2) ∧ z 1 ∈ Set.Icc (-(η / 2)) (η / 2) ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ η / 2}
    ∃ Φ_dock : SmoothDiffeo4D M,
      K_box ⊆ U_dock ∧
      IsCompact (F_dock '' K_box) ∧
      (∀ x : M, x ∉ F_dock '' K_box → Φ_dock x = x) ∧
      MapsTo Φ_dock (F_dock '' K_box) (F_dock '' K_box) ∧
      (∀ (t y₁ : ℝ) (w : Euc 2), |t| ≤ η / 4 → |y₁| ≤ η / 6 → ‖w‖ ≤ η / 4 →
        Φ_dock (F_dock (WithLp.toLp 2 ![t, y₁, w 0, w 1])) =
          F_dock (WithLp.toLp 2 ![1 + t, y₁, w 0, w 1])) := by
  intro U_dock K_box
  have hK_sub : K_box ⊆ U_dock := fun z hz => by
    have h2 : |z 2| ≤ η / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans hz.2.2
    have h3 : |z 3| ≤ η / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans hz.2.2
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      abs_lt.mpr ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩, by linarith, by linarith⟩
  have hK_eq : {z : Euc4 | z 0 ∈ Set.Icc ((0 : ℝ) - η / 4 - η / 4) ((1 : ℝ) + η / 4 + η / 4) ∧
      z 1 ∈ Set.Icc (-(η / 2)) (η / 2) ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ η / 2} = K_box := by
    ext z; simp only [K_box, mem_ofPred_eq, mem_Icc]; constructor <;> rintro ⟨⟨h0a, h0b⟩, h1, h2⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  obtain ⟨Φ_dock, hFix, hMaps, hSlide⟩ := swV3BGlue04_guidedTube_slide_diffeo hU_open hF_cd hF_bij hF_inj
    (s₀ := 0) (s₁ := 1) (r_t := η / 4) (δ_t := η / 4) (r_s := η / 2) (r_in := η / 4) (r_out := η / 2)
    zero_lt_one (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (hK_eq ▸ hK_sub)
  have hOpen_sub : {z : Euc4 | z 0 ∈ Set.Ioo ((0 : ℝ) - η / 4 - η / 4) ((1 : ℝ) + η / 4 + η / 4) ∧
      z 1 ∈ Set.Ioo (-(η / 2)) (η / 2) ∧ ‖(euc4ToEuc2Prod z).2‖ < η / 2} ⊆ K_box := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨hz.2.1.1.le, hz.2.1.2.le⟩, hz.2.2.le⟩
  refine ⟨Φ_dock, hK_sub, swM1Donor05_isCompact_slideBox.image_of_continuousOn (hF_cd.continuousOn.mono hK_sub),
    fun x hx => hFix x fun h => hx (Set.image_mono hOpen_sub h), ?_, fun t y₁ w ht hy₁ hw => ?_⟩
  · intro x hx
    by_cases ho : x ∈ F_dock '' {z : Euc4 | z 0 ∈ Set.Ioo ((0 : ℝ) - η / 4 - η / 4) ((1 : ℝ) + η / 4 + η / 4) ∧
        z 1 ∈ Set.Ioo (-(η / 2)) (η / 2) ∧ ‖(euc4ToEuc2Prod z).2‖ < η / 2}
    · exact Set.image_mono hOpen_sub (hMaps ho)
    · rw [hFix x ho]; exact hx
  · simpa only [zero_add] using hSlide t y₁ w ht (by linarith) hw

omit [SecondCountableTopology M] in
/-- Shrinks the lifted `SwM1Donor_04` docking slide support `S_dock` to avoid any closed set `Z_avoid`
disjoint from the compact 1D docking arc `t ∈ [0, 1] ↦ F_dock ![t, 0, 0, 0]`. -/
theorem swM1Donor05_preTip_docking_avoid_closed
    {δ : ℝ} (hδ0 : 0 < δ) {F_dock : Euc4 → M}
    (hU_open : IsOpen {z : Euc4 | z 0 ∈ Set.Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ})
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_dock
      {z : Euc4 | z 0 ∈ Set.Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ})
    (hF_bij : ∀ z ∈ {z : Euc4 | z 0 ∈ Set.Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_dock z) ∘ F_dock) z))
    (hF_inj : Set.InjOn F_dock
      {z : Euc4 | z 0 ∈ Set.Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ})
    {Z_avoid : Set M} (hZ_cl : IsClosed Z_avoid)
    (hArc_clear : ∀ t ∈ Set.Icc (0 : ℝ) 1, F_dock (WithLp.toLp 2 ![t, 0, 0, 0]) ∉ Z_avoid) :
    let U_dock : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ}
    ∃ (S_dock : Set M) (Φ_dock : SmoothDiffeo4D M),
      IsCompact S_dock ∧ S_dock ⊆ F_dock '' U_dock ∧ Disjoint S_dock Z_avoid ∧
      (∀ x : M, x ∉ S_dock → Φ_dock x = x) ∧ MapsTo Φ_dock S_dock S_dock ∧
      Φ_dock (F_dock (WithLp.toLp 2 ![0, 0, 0, 0])) = F_dock (WithLp.toLp 2 ![1, 0, 0, 0]) := by
  intro U_dock
  let K_seg : Set Euc4 := (fun t : ℝ => (WithLp.toLp 2 ![t, 0, 0, 0] : Euc4)) '' Set.Icc 0 1
  have hseg_cont : Continuous (fun t : ℝ => (WithLp.toLp 2 ![t, 0, 0, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id; all_goals exact continuous_const)
  have hKseg_cpt : IsCompact K_seg := isCompact_Icc.image hseg_cont
  let U_ok : Set Euc4 := U_dock ∩ F_dock ⁻¹' Z_avoidᶜ
  have hUok_open : IsOpen U_ok := hF_cd.continuousOn.isOpen_inter_preimage hU_open hZ_cl.isOpen_compl
  have hKseg_sub : K_seg ⊆ U_ok := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨⟨by change -δ < t; linarith [ht.1], by change t < 1 + δ; linarith [ht.2]⟩, ?_, ?_, ?_⟩, hArc_clear t ht⟩ <;>
      simpa using hδ0
  obtain ⟨ρ, hρ0, hρ_sub⟩ := hKseg_cpt.exists_thickening_subset_open hUok_open hKseg_sub
  let η : ℝ := min (δ / 2) (ρ / 2)
  have hη0 : 0 < η := lt_min (half_pos hδ0) (half_pos hρ0)
  obtain ⟨Φ_dock, hK_sub, hS_cpt, hFix, hMaps, hSlide⟩ :=
    swM1Donor05_dockTube_slide_diffeo hδ0 hη0 (min_le_left _ _) hU_open hF_cd hF_bij hF_inj
  refine ⟨_, Φ_dock, hS_cpt, Set.image_mono hK_sub, Set.disjoint_left.mpr ?_, hFix, hMaps, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    let t_cl : ℝ := min 1 (max 0 (z 0))
    have ht_mem : t_cl ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have hd0 : |z 0 - t_cl| ≤ η / 2 := by
      rw [abs_le]; constructor <;> dsimp only [t_cl]
      · rcases le_total (z 0) 0 with h | h
        · rw [max_eq_left h, min_eq_right zero_le_one]; linarith [hz.1.1]
        · rw [max_eq_right h]; rcases le_total 1 (z 0) with h1 | h1
          · rw [min_eq_left h1]; linarith
          · rw [min_eq_right h1]; linarith
      · rcases le_total (z 0) 0 with h | h
        · rw [max_eq_left h, min_eq_right zero_le_one]; linarith
        · rw [max_eq_right h]; rcases le_total 1 (z 0) with h1 | h1
          · rw [min_eq_left h1]; linarith [hz.1.2]
          · rw [min_eq_right h1]; linarith
    have hd1 : |z 1| ≤ η / 2 := abs_le.mpr hz.2.1
    have hηρ : η ≤ ρ / 2 := min_le_right _ _
    have hsq : ‖z - WithLp.toLp 2 ![t_cl, 0, 0, 0]‖ ^ 2 < ρ ^ 2 := by
      have h23 : (z 2) ^ 2 + (z 3) ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs]
      change |z 0 - t_cl| ^ 2 + |z 1 - 0| ^ 2 + |z 2 - 0| ^ 2 + |z 3 - 0| ^ 2 < ρ ^ 2
      simp only [sub_zero, sq_abs]
      rw [← sq_abs (z 0 - t_cl), ← sq_abs (z 1), add_assoc, h23]
      nlinarith [abs_nonneg (z 0 - t_cl), abs_nonneg (z 1), norm_nonneg (euc4ToEuc2Prod z).2, hz.2.2]
    have hdist : dist z (WithLp.toLp 2 ![t_cl, 0, 0, 0]) < ρ := by
      rw [dist_eq_norm]; nlinarith [norm_nonneg (z - WithLp.toLp 2 ![t_cl, 0, 0, 0])]
    exact (hρ_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨t_cl, ht_mem, rfl⟩, hdist⟩)).2
  · have h0 := hSlide 0 0 0 (by simp; linarith) (by simp; linarith) (by simp; linarith)
    simpa only [add_zero, PiLp.zero_apply] using h0

end ObstaclesAndDockLift

/-! ## Section 2: Clean Offset Selection Avoiding Stage-1 B-Offsets & Self-Hit Points -/

section CleanOffsetAvoidPoint

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

private lemma swM1Donor05_sin_pi_eq_imp {t t₀ : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hsin : Real.sin (Real.pi * t) = Real.sin (Real.pi * t₀)) :
    t = t₀ ∨ t = 1 - t₀ := by
  let f : ℝ → ℝ := fun s => min s (1 - s)
  have hf_mem : ∀ s ∈ Set.Ioc (0 : ℝ) 1, Real.pi * f s ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun s hs => by
    have hpi := Real.pi_pos
    have h0 : 0 ≤ f s := le_min hs.1.le (by linarith [hs.2])
    have hhalf : f s ≤ 1 / 2 := by
      rcases le_total s (1 / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩
  have hf_sin : ∀ s : ℝ, Real.sin (Real.pi * f s) = Real.sin (Real.pi * s) := fun s => by
    dsimp only [f]
    rcases le_total s (1 - s) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.sin_pi_sub]
  have hfeq : f t = f t₀ := by
    have h := Real.strictMonoOn_sin.injOn (hf_mem t ht) (hf_mem t₀ ht₀) (by rw [hf_sin, hf_sin, hsin])
    exact mul_left_cancel₀ Real.pi_ne_zero h
  dsimp only [f] at hfeq
  rcases le_total t (1 - t) with h1 | h1 <;> rcases le_total t₀ (1 - t₀) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2] at hfeq; exact Or.inl hfeq
  · rw [min_eq_left h1, min_eq_right h2] at hfeq; exact Or.inr hfeq
  · rw [min_eq_right h1, min_eq_left h2] at hfeq; exact Or.inr (by linarith)
  · rw [min_eq_right h1, min_eq_right h2] at hfeq; exact Or.inl (by linarith)

/-- Picks a clean offset `α_end ∈ (0, min (α_y / 2) α_cap) \ F_extra` avoiding BOTH all Stage-1
B-offsets at `l_y` (`w_end = 0`) AND any fixed point `m₀ : M` along `t ∈ (0, 1]` of `swM1Donor04DockChart`
(making `SwM1Donor_04` 100% self-hit safe!). -/
theorem swM1Donor05_cleanOffset_avoid_finite_and_point
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (l_y : Qv.Q.S.κ) {α_y α_cap : ℝ} (hαy0 : 0 < α_y) (hαy200 : α_y ≤ 1 / 200)
    (hαcap : 0 < α_cap) (w_att : BoundaryS1)
    {F_extra : Set ℝ} (hFex_fin : F_extra.Finite) (m₀ : M) :
    ∃ α_end : ℝ,
      0 < α_end ∧ α_end < α_y / 2 ∧ α_end < α_cap ∧ α_end ∉ F_extra ∧
      (∀ w_idx,
        (Qv.Q.cornerChart l_y).chart.scaledEmbed
          (swarmMeridianBExt (euc2ProdToEuc4 (swarmPuncDiskDiffeo2D.toEquiv w_att.1,
            WithLp.toLp 2 ![0, -(8 * α_end)]))) ∉ Set.range (G.C w_idx).disc.core) ∧
      (∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1, ∀ (θ : ℝ), ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        swM1Donor04DockChart Qv l_y r θ α_y α_end (1 / 8) 0 (WithLp.toLp 2 ![t, 0, 0, 0]) ≠ m₀) := by
  classical
  let u_hi : ℝ := min (α_y / 2) α_cap
  have hu_hi : 0 < u_hi := lt_min (half_pos hαy0) hαcap
  let K_chart : Set M := (Qv.Q.cornerChart l_y).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  have hK_cpt : IsCompact K_chart := (isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
    ((Qv.Q.cornerChart l_y).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l_y).scale_four.le)
  let S_hit : Set (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    {w_idx | (Set.range (G.C w_idx).disc.framing ∩ K_chart).Nonempty}
  let f_α : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ := fun w_idx =>
    match w_idx with
    | ⟨k, ⟨.inr j, hpar'⟩⟩ => S1.parTorusAlpha k (j.cast (sep.hG_eq k)) hpar'
    | ⟨_, ⟨.inl _, _⟩⟩ => 0
  have hFs1_fin : (f_α '' S_hit).Finite := (G.lf.finite_nonempty_inter_compact hK_cpt).image f_α
  let F_pt : Set ℝ :=
    {α | α ∈ Set.Ioo 0 u_hi ∧ ∃ r ∈ Set.Ioo (1 / 2 : ℝ) 1, ∃ (θ : ℝ), ∃ t ∈ Set.Ioc (0 : ℝ) 1,
      swM1Donor04DockChart Qv l_y r θ α_y α (1 / 8) 0 (WithLp.toLp 2 ![t, 0, 0, 0]) = m₀}
  have hFpt_fin : F_pt.Finite := by
    by_cases hne : F_pt.Nonempty
    · obtain ⟨α₀, hα₀_ioo, r₀, hr₀, θ₀, t₀, ht₀, hm₀⟩ := hne
      let α₁ : ℝ := if t₀ = 1 then α₀ else ((8 * α_y) * (1 - 2 * t₀) + 8 * α₀ * t₀) / (8 * (1 - t₀))
      refine ((Set.finite_singleton α₀).union (Set.finite_singleton α₁)).subset fun α hα => ?_
      rcases hα with ⟨hα_ioo, r', hr', θ', t', ht', hm'⟩
      have hα_lt : α < α_y / 2 := hα_ioo.2.trans_le (min_le_left _ _)
      have hα₀_lt : α₀ < α_y / 2 := hα₀_ioo.2.trans_le (min_le_left _ _)
      have hparam_ok : ∀ (a rr th tt : ℝ), 0 < a → a < α_y / 2 → rr ∈ Set.Ioo (1 / 2 : ℝ) 1 →
          tt ∈ Set.Ioc (0 : ℝ) 1 →
          let p := euc2ProdToEuc4 (rr • rotAngle2D th torusBaseE0,
            WithLp.toLp 2 ![(1 / 8 : ℝ) * Real.sin (Real.pi * tt), -(8 * α_y) * (1 - tt) + -(8 * a) * tt])
          |p 2| ≤ 1 ∧ |p 3| ≤ 1 ∧ swarmMeridianBExt p ∈ Metric.closedBall (0 : Euc4) 4 := by
        intro a rr th tt ha0 ha2 hrr htt p
        have hp2 : |p 2| ≤ 1 / 8 := by
          change |(1 / 8 : ℝ) * Real.sin (Real.pi * tt)| ≤ 1 / 8
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
          exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
        have hp3 : |p 3| ≤ 1 / 4 := by
          change |-(8 * α_y) * (1 - tt) + -(8 * a) * tt| ≤ 1 / 4
          rw [abs_le]; constructor <;> nlinarith [htt.1, htt.2]
        have hu1 : ‖euc4FstCLM p‖ ≤ 1 := by
          simp only [p, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith [hrr.1] : 0 ≤ rr),
            norm_rotAngle2D]
          have : ‖torusBaseE0‖ = 1 := by simp [torusBaseE0, EuclideanSpace.norm_eq]
          rw [this, mul_one]; exact hrr.2.le
        exact ⟨hp2.trans (by norm_num), hp3.trans (by norm_num),
          childALead09_swarmMeridianBExt_mem_closedBall4 (by linarith)⟩
      have haxis : ∀ (a rr th tt : ℝ),
          swM1Donor04DockModel rr th α_y a (1 / 8) 0 (WithLp.toLp 2 ![tt, 0, 0, 0]) =
            swarmMeridianBExt (euc2ProdToEuc4 (rr • rotAngle2D th torusBaseE0,
              WithLp.toLp 2 ![(1 / 8 : ℝ) * Real.sin (Real.pi * tt), -(8 * α_y) * (1 - tt) + -(8 * a) * tt])) := by
        intro a rr th tt
        dsimp only [swM1Donor04DockModel]
        congr 1; congr 1; apply Prod.ext
        · simp
        · ext i; fin_cases i <;> simp
      have h1 := hparam_ok α r' θ' t' hα_ioo.1 hα_lt hr' ht'
      have h0 := hparam_ok α₀ r₀ θ₀ t₀ hα₀_ioo.1 hα₀_lt hr₀ ht₀
      have hEq_mod : swM1Donor04DockModel r' θ' α_y α (1 / 8) 0 (WithLp.toLp 2 ![t', 0, 0, 0]) =
          swM1Donor04DockModel r₀ θ₀ α_y α₀ (1 / 8) 0 (WithLp.toLp 2 ![t₀, 0, 0, 0]) := by
        apply (Qv.Q.cornerChart l_y).chart.scaledEmbed_injOn (Qv.Q.cornerChart l_y).scale_four.le
        · rw [haxis]; exact h1.2.2
        · rw [haxis]; exact h0.2.2
        · exact hm'.trans hm₀.symm
      rw [haxis, haxis] at hEq_mod
      have hp_eq := childALead09_swarmMeridianBExt_injOn_box
        (h1.1.trans (by norm_num)) (h1.2.1.trans (by norm_num))
        (h0.1.trans (by norm_num)) (h0.2.1.trans (by norm_num)) hEq_mod
      have hsin_eq : Real.sin (Real.pi * t') = Real.sin (Real.pi * t₀) := by
        have hc := congrArg (fun q : Euc4 => (euc4ToEuc2Prod q).2 0) hp_eq
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hc
        change (1 / 8 : ℝ) * Real.sin (Real.pi * t') = (1 / 8 : ℝ) * Real.sin (Real.pi * t₀) at hc
        linarith
      have hw1_eq : -(8 * α_y) * (1 - t') + -(8 * α) * t' = -(8 * α_y) * (1 - t₀) + -(8 * α₀) * t₀ := by
        have hc := congrArg (fun q : Euc4 => (euc4ToEuc2Prod q).2 1) hp_eq
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hc
        exact hc
      rcases swM1Donor05_sin_pi_eq_imp ht' ht₀ hsin_eq with rfl | rfl
      · exact Or.inl (Set.mem_singleton_iff.mpr (by nlinarith [ht₀.1]))
      · have hne1 : t₀ ≠ 1 := fun h => by linarith [ht'.1]
        refine Or.inr ?_
        change α = α₁
        simp only [α₁, hne1, ite_false]
        have hpos : 8 * (1 - t₀) ≠ 0 := by linarith [ht'.1]
        field_simp [hpos]; linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
  obtain ⟨α_end, ⟨hα_pos, hα_lt⟩, hα_not⟩ :=
    ((Set.Ioo_infinite hu_hi).sdiff ((hFs1_fin.union hFex_fin).union hFpt_fin)).nonempty
  have hα_half : α_end < α_y / 2 := hα_lt.trans_le (min_le_left _ _)
  have hα_cap_lt : α_end < α_cap := hα_lt.trans_le (min_le_right _ _)
  refine ⟨α_end, hα_pos, hα_half, hα_cap_lt, fun h => hα_not (Or.inl (Or.inr h)), ?_, ?_⟩
  · intro w_idx hmem
    have hu1 : ‖swarmPuncDiskDiffeo2D.toEquiv w_att.1‖ = 1 := by
      rw [norm_swarmPuncDiskDiffeo2D]; exact mem_sphere_zero_iff_norm.mp w_att.2
    have hw_le : ‖(WithLp.toLp 2 ![(0 : ℝ), -(8 * α_end)] : Euc 2)‖ ≤ 1 / 2 := by
      have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), -(8 * α_end)] : Euc 2)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_zero,
          zero_pow (by norm_num : 2 ≠ 0), zero_add, sq_abs]; nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -(8 * α_end)] : Euc 2)]
    obtain ⟨_, _, hChar⟩ := swM1Donor04_negMeridianB_wall_clear_M1_and_caps (sep := sep) hFull G l_y
      hu1 hw_le (by change -(1 / 2 : ℝ) ≤ -(8 * α_end); linarith) (by change -(8 * α_end) < 0; linarith)
    obtain ⟨k, j, hpar', rfl, _, _, hw1⟩ := hChar w_idx hmem
    have hα_eq' : α_end = f_α ⟨k, .inr j, hpar'⟩ := by
      dsimp only [f_α]; change -(8 * α_end) = -(8 * S1.parTorusAlpha k (j.cast (sep.hG_eq k)) hpar') at hw1; linarith
    have hmem_K : (Qv.Q.cornerChart l_y).chart.scaledEmbed
        (swarmMeridianBExt (euc2ProdToEuc4 (swarmPuncDiskDiffeo2D.toEquiv w_att.1,
          WithLp.toLp 2 ![0, -(8 * α_end)]))) ∈ K_chart :=
      ⟨_, childALead09_swarmMeridianBExt_mem_closedBall4 (by
        simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod_euc2ProdToEuc4, hu1]; norm_num), rfl⟩
    exact hα_not (Or.inl (Or.inl ⟨⟨k, .inr j, hpar'⟩, ⟨_, (G.C _).disc.range_core_subset hmem, hmem_K⟩, hα_eq'.symm⟩))
  · intro r' hr' θ' t' ht' hEq
    exact hα_not (Or.inr ⟨⟨hα_pos, hα_lt⟩, r', hr', θ', t', ht', hEq⟩)

end CleanOffsetAvoidPoint

/-! ## Section 3: Simultaneous Multi-Crossing B-Partner Source-Local Pre-Wall Push Cap -/

section MultiCrossingBPartnerPushCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **Simultaneous Multi-Crossing B-Partner Source-Local Pre-Wall Push Cap**:
For ANY branch `x` and ANY finite injective family `u : Fin m → Sel.P x` of B-partner crossings
on `x` (self-hit safe! A-partner crossings and the entire native outer collar `G.r_col x ≤ ‖p.1‖`
100% untouched!), produces ONE single `D : SmoothCap4D (s2bParBdry x)` pushing EVERY `u i` to
clean-offset pre-wall center `swCaseAAltRealWallChart Qv (l_y i) (arcsin(-(8 * α_end i))) (θ₀ i) e ![r_dock i, 0, 0, 0]`,
with `HasControlDiameter r (extra05E_r1BodyRadius η_fill)`, `swBBPush06ParBranchP1Obs`/`v6StepDKbB`-clear
supports, and full `OpenD2` 2D-core `v6StepDKbB Qv`-clearance! -/
theorem swM1Donor05_multiCrossing_BPartner_sourceLocal_preWall_cap
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {m : ℕ} (u : Fin m → Sel.P x) (hu_inj : Function.Injective u)
    (k_y : Fin m → Qv.Q.S.κ)
    (j_y : ∀ i : Fin m, Fin (S1.T (k_y i)).stage.toThickened.genus)
    (hpar : ∀ i : Fin m, S1.isParTorus (k_y i) ((j_y i).cast (sep.hG_eq (k_y i))))
    (hy_eq : ∀ i : Fin m, (Sel.partner x (u i)).1 = ⟨k_y i, ⟨.inr (j_y i), hpar i⟩⟩)
    (l_y : Fin m → Qv.Q.S.κ) (sgn : Fin m → Bool)
    (α_y ρ_y : Fin m → ℝ)
    {hα : ∀ i, |α_y i| ≤ 1 / 16} {hρ0 : ∀ i, 0 < ρ_y i} {hρ32 : ∀ i, ρ_y i ≤ 1 / 32}
    (hk_ex : ∀ i, ∃ hA hB, S1.kind (k_y i) ((j_y i).cast (sep.hG_eq (k_y i))) =
      .parallelTorus (l_y i) (sgn i) (α_y i) (ρ_y i) (hα i) (hρ0 i) (hρ32 i) hA hB)
    (α_cap : Fin m → ℝ) (hαcap : ∀ i, 0 < α_cap i)
    (F_extra : Fin m → Set ℝ) (hFex_fin : ∀ i, (F_extra i).Finite) :
    let y : Fin m → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq :=
      fun i => ⟨k_y i, ⟨.inr (j_y i), hpar i⟩⟩
    ∃ (D : SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (a α_end r_dock θ₀ : Fin m → ℝ) (S_tot : Fin m → Set M),
      (∀ i, 0 < a i ∧ closedBall (u i).1.1 (2 * a i) ⊆ ball (0 : Euc 2) (G.r_col x)) ∧
      Pairwise (fun i j => Disjoint (closedBall (u i).1.1 (2 * a i)) (closedBall (u j).1.1 (2 * a j))) ∧
      (∀ (i : Fin m) (v : Sel.P x), (∀ j, u j ≠ v) → v.1.1 ∉ closedBall (u i).1.1 (2 * a i)) ∧
      (∀ (i : Fin m) (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (w : Sel.P z),
        (Sel.partner z w).1 = x → (Sel.partner z w).2.1 ∉ closedBall (u i).1.1 (2 * a i)) ∧
      (∀ i, 0 < α_end i ∧ α_end i < α_y i / 2 ∧ α_end i < α_cap i ∧ α_end i ∉ F_extra i) ∧
      (∀ i, max (1 / 2) (G.r_col (y i)) < r_dock i ∧ r_dock i < 1) ∧
      (∀ i (e : ℝ), D.disc.core (u i).1 =
        swCaseAAltRealWallChart Qv (l_y i) (Real.arcsin (-(8 * α_end i))) (θ₀ i) e
          (WithLp.toLp 2 ![r_dock i, 0, 0, 0])) ∧
      (∀ p : StandardHandle, (∀ i, 2 * a i ≤ ‖p.1.1 - (u i).1.1‖) →
        D.disc.framing p = (G.C x).disc.framing p) ∧
      (∀ q : ClosedD2, (∀ i, a i ≤ ‖q.1 - (u i).1.1‖) → D.disc.core q = (G.C x).disc.core q) ∧
      (∀ p : StandardHandle, G.r_col x ≤ ‖p.1.1‖ → D.disc.framing p = (G.C x).disc.framing p) ∧
      (∀ i, IsCompact (S_tot i) ∧
        Disjoint (S_tot i) (swBBPush06ParBranchP1Obs sep x ∪ v6StepDKbB Qv ∪
          stage3WhitneyObstacle P Qv.Q.S.F' ∪ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x).map)) ∧
      Set.range D.disc.framing ⊆ Set.range (G.C x).disc.framing ∪ ⋃ i, S_tot i ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range D.disc.framing) ∧
      (∀ q : ClosedD2, ‖q.1‖ < 1 → D.disc.core q ∉ v6StepDKbB Qv) := by
  classical
  intro y
  choose hA hB hk using hk_ex
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Step 1: Disjoint source balls on `x` avoiding other crossings in `Sel.P x` and all retained preimages.
  obtain ⟨N_sel, e_sel, r₀, hr₀, hsub₀, hdis₀, hret₀⟩ :=
    swMultiGlue_actual_branch_crossing_balls Sel x (lam := 1) (R_lim := G.r_col x)
      zero_lt_one (by simp) (fun _ => 1) (fun _ => zero_lt_one)
  simp only [one_smul] at hsub₀ hdis₀ hret₀
  let a₀ (i : Fin m) : ℝ := r₀ (e_sel.symm (u i))
  have ha₀_pos (i : Fin m) : 0 < a₀ i := (hr₀ _).1
  have hsub_a₀ (i : Fin m) : closedBall (u i).1.1 (2 * a₀ i) ⊆ ball (0 : Euc 2) (G.r_col x) := by
    simpa only [a₀, Equiv.apply_symm_apply] using hsub₀ (e_sel.symm (u i))
  have hdis_a₀ : Pairwise fun i j =>
      Disjoint (closedBall (u i).1.1 (2 * a₀ i)) (closedBall (u j).1.1 (2 * a₀ j)) := fun i j hij => by
    simpa only [a₀, Equiv.apply_symm_apply] using
      hdis₀ (e_sel.symm.injective.ne (hu_inj.ne hij))
  have hret_a₀ (i : Fin m) (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (w : Sel.P z)
      (hz : (Sel.partner z w).1 = x) : (Sel.partner z w).2.1 ∉ closedBall (u i).1.1 (2 * a₀ i) := by
    simpa only [a₀, Equiv.apply_symm_apply] using hret₀ (e_sel.symm (u i)) z w hz
  -- Step 2: Simultaneous clean-chord tubes via `SwAlphaBody_06` + automatic `htip_clean`.
  let r_src (p : S2BPuncIdx Sel) : ℝ := (1 - ‖p.2.1.1‖) / 2
  have hr_src (p : S2BPuncIdx Sel) : 0 < r_src p :=
    half_pos (sub_pos.mpr ((Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2))
  obtain ⟨d_ch, t_max, ε_t, _, w_att, Ψ_aff, _, ht_max, hε_t, _, hw_att, hΨ_axis,
      hΦ_cd, hΦ_bij, hΦ_inj, _, _, _, hTube_Zcore, _, hTube_third, hTube0, hTube1⟩ :=
    swAlphaBody06_actual_simultaneous_straightTubeCharts hFull G Sel r_src (fun _ => 1)
      hr_src (fun _ => zero_lt_one) (δ_tip := 1 / 2) (by norm_num) (by norm_num)
  let p_i (i : Fin m) : S2BPuncIdx Sel := ⟨x, u i⟩
  let Φ_tube (i : Fin m) : Euc4 → M := (G.C (Sel.partner x (u i)).1).disc.extMap ∘ (Ψ_aff (p_i i)).toEquiv
  let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  let U_tube (i : Fin m) : Set Euc4 := Metric.thickening (ε_t (p_i i)) K_seg
  have htip_clean (i : Fin m) : ∀ w_idx, w_idx ≠ y i →
      (G.C (y i)).disc.core (boundaryS1ToD2 (w_att (p_i i))) ∉ Set.range (G.C w_idx).disc.core := by
    intro w_idx hwne ⟨q, hq⟩
    have hmem_tube : (G.C w_idx).disc.core q ∈ Φ_tube i '' U_tube i := by
      refine ⟨WithLp.toLp 2 ![1, 0, 0, 0],
        Metric.self_subset_thickening (hε_t (p_i i)) K_seg ⟨⟨zero_le_one, le_rfl⟩, rfl, rfl, rfl⟩, ?_⟩
      have hcast : ∀ (y₁ y₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hy : y₁ = y₂) (q' : ClosedD2),
          (G.C y₁).disc.core q' = (G.C y₂).disc.core q' := fun _ _ hy _ => by subst hy; rfl
      exact (hTube1 (p_i i)).trans ((hcast _ _ (hy_eq i) _).trans hq.symm)
    rcases hTube_third (p_i i) w_idx q hmem_tube with ⟨hw_eq_x, hq_ball⟩ | ⟨hw_eq, _⟩
    · rw [hw_eq_x] at hq
      have hq_open : (q : Euc 2) ∈ OpenD2 := by
        rw [mem_ball_zero_iff]
        have hlt := mem_ball.mp hq_ball; rw [dist_eq_norm] at hlt
        have htri := norm_le_norm_sub_add q.1 (u i).1.1
        have hu1 : ‖(u i).1.1‖ < 1 := (Sel.P_lt_rcol x (u i).1 (u i).2).trans (G.hr_col x).2
        dsimp only [r_src, p_i] at hlt; linarith
      have htip_s1 : (G.C (y i)).disc.core (boundaryS1ToD2 (w_att (p_i i))) ∈ s2bZopen Qv S1 := by
        have hbd : (G.C (y i)).disc.core (boundaryS1ToD2 (w_att (p_i i))) ∈
            Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (y i)).map :=
          ⟨⟨(boundaryS1ToD2 (w_att (p_i i)), ⟨0, mem_closedBall_self zero_le_one⟩), (w_att (p_i i)).2⟩,
            ((G.C (y i)).disc.agrees_boundary _).symm⟩
        exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k_y i,
          (S1.T (k_y i)).stage.toThickened.basisB_subset (j_y i) hbd⟩))
      exact G.open_disj x q hq_open (hq ▸ htip_s1)
    · exact hwne (hw_eq.trans (hy_eq i))
  -- Step 3: Clean offset `α_end i` & `SwM1Donor_04` docking tube for each `i`.
  have hα_bnds (i : Fin m) : 0 < α_y i ∧ α_y i ≤ 1 / 200 := by
    have hb := hClear.1 ⟨k_y i, (j_y i).cast (sep.hG_eq (k_y i)), hpar i⟩
    obtain ⟨_, _, hα_eq, _⟩ := S1.parTorus_eq_of_kind (k_y i) ((j_y i).cast (sep.hG_eq (k_y i))) (hk i) (hpar i)
    exact ⟨hα_eq ▸ hb.1, hα_eq ▸ hb.2.1⟩
  choose α_end hαe0 hαe_half hαe_cap hαe_ex hαe_clean hαe_pt using fun i =>
    swM1Donor05_cleanOffset_avoid_finite_and_point hFull G (l_y i) (hα_bnds i).1 (hα_bnds i).2
      (hαcap i) (w_att (p_i i)) (hFex_fin i) ((G.C x).disc.core (u i).1)
  have hDock (i : Fin m) :=
    swM1Donor04_preTip_docking_tube_param hFull hClear hCar_sub G Sel (p_i i) (k_y i) (j_y i) (hpar i)
      (hy_eq i) (l_y i) (sgn i) (hk i) (hw_att (p_i i)) (htip_clean i)
      (hαe0 i) (by linarith [hαe_half i, (hα_bnds i).1]) le_rfl (by norm_num)
      (Or.inr fun w_idx _ => hαe_clean i w_idx)
  choose s_dock r_dock θ₀ δ_dock hu_dock hs_pos hs_lt1 hr_max hr_lt1 _ hδ_pos hδ_le
      hUd_open hFd_cd hFd_bij hFd_inj hFd0 hFd1 hFd_clear using hDock
  let U_dock (i : Fin m) : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Ioo (-(δ_dock i)) (1 + δ_dock i) ∧ |z 1| < δ_dock i ∧ |z 2| < δ_dock i ∧ |z 3| < δ_dock i}
  let F_dock (i : Fin m) : Euc4 → M := swM1Donor04DockChart Qv (l_y i) (r_dock i) (θ₀ i) (α_y i) (α_end i) (1 / 8) 0
  -- Step 4: Controlled open room `N` containing `G.C x`, all `G.C (y i)`, `(S1.T (k_y i))`, and `K_arm i ⊇ S_dock i`.
  let K_arm (i : Fin m) : Set M := (Qv.Q.cornerChart (l_y i)).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  have hKarm_cpt (i : Fin m) : IsCompact (K_arm i) :=
    (isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
      ((Qv.Q.cornerChart (l_y i)).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart (l_y i)).scale_four.le)
  have hKarm_sub (i : Fin m) : K_arm i ⊆ (Qv.Q.cornerChart (l_y i)).chart.imgBall :=
    (Qv.Q.cornerChart (l_y i)).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart (l_y i)).scale_four.le
  have hKarm_small (i : Fin m) : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (K_arm i) :=
    (hasControlDiameter_mono_radius (extra05E_piece_twoRoundEta_le η_fill)
      (Qv.Q.cornerChart (l_y i)).imgBall_small).mono (hKarm_sub i)
  have hKarm_meet (i : Fin m) : ((S1.T (y i).1).stage.toThickened.thickening ∩ K_arm i).Nonempty := by
    let pa : attachingRegion :=
      ⟨(boundaryS1ToD2 (w_att (p_i i)), ⟨0, mem_closedBall_self zero_le_one⟩), (w_att (p_i i)).2⟩
    refine ⟨(G.C (y i)).disc.core (boundaryS1ToD2 (w_att (p_i i))), ?_, ?_⟩
    · exact (S1.T (k_y i)).stage.toThickened.basisB_subset (j_y i) ⟨pa, ((G.C (y i)).disc.agrees_boundary pa).symm⟩
    · have hcol : (G.C (y i)).disc.core (boundaryS1ToD2 (w_att (p_i i))) =
          (s2bInitCap sep (y i)).disc.framing (boundaryS1ToD2 (w_att (p_i i)), ⟨0, mem_closedBall_self zero_le_one⟩) :=
        G.collar (y i) _ (by change G.r_col (y i) ≤ ‖(w_att (p_i i)).1‖; rw [mem_sphere_zero_iff_norm.mp (w_att (p_i i)).2]; exact (G.hr_col (y i)).2.le)
      have hhalf : (1 / 2 : ℝ) ≤ ‖(w_att (p_i i)).1‖ := by rw [mem_sphere_zero_iff_norm.mp (w_att (p_i i)).2]; norm_num
      have hb_eq := (sep.hCpar_collar (k_y i) (j_y i) (hpar i) (boundaryS1ToD2 (w_att (p_i i)), ⟨0, mem_closedBall_self zero_le_one⟩) hhalf).2
      have hhb := S1.parTorus_bounds (k_y i) ((j_y i).cast (sep.hG_eq (k_y i))) (hpar i)
      obtain ⟨_, _, _, _, hu_eq, hw_eq, hfr_eq⟩ := sub25BInj_parSubCap_framing_mem
        (outCaps.toF3S2.clean.capB (S1.parTorusLabel (k_y i) ((j_y i).cast (sep.hG_eq (k_y i))) (hpar i)))
        (S1.parTorusSgn (k_y i) ((j_y i).cast (sep.hG_eq (k_y i))) (hpar i))
        (extra05E_abs_neg_eight_le_half hhb.1) hhb.2.1 hhb.2.2
        (boundaryS1ToD2 (w_att (p_i i)), ⟨0, mem_closedBall_self zero_le_one⟩)
      obtain ⟨hl_eq, _, _, _⟩ := S1.parTorus_eq_of_kind (k_y i) ((j_y i).cast (sep.hG_eq (k_y i))) (hk i) (hpar i)
      rw [hcol]; change (sep.C_parB (k_y i) (j_y i) (hpar i)).disc.framing _ ∈ K_arm i
      rw [hb_eq, hfr_eq, outCaps.toF3S2.clean.capB_outer_eq _ _ (by rw [hu_eq]; exact hhalf)]
      dsimp only [K_arm]; rw [hl_eq]
      exact ⟨_, childALead09_swarmMeridianBExt_mem_closedBall4 (by
        simp only [handleToEuc4, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod_euc2ProdToEuc4, hu_eq]
        change ‖(w_att (p_i i)).1‖ ≤ 2
        rw [mem_sphere_zero_iff_norm.mp (w_att (p_i i)).2]; norm_num), rfl⟩
  have hMeet_xy (i : Fin m) : (Set.range (G.C x).disc.framing ∩ Set.range (G.C (y i)).disc.core).Nonempty := by
    refine ⟨(G.C x).disc.core (u i).1, (G.C x).disc.range_core_subset ⟨_, rfl⟩, ?_⟩
    have hh := (Sel.partner_hit x (u i)).symm
    dsimp only [y]; rw [← hy_eq i]; exact ⟨(Sel.partner x (u i)).2, hh⟩
  obtain ⟨N_room, hN_open, hN_sub, hN_diam⟩ :=
    sub24Seal_multiPartner_bodyRoom_with_donors x y hMeet_xy (id : Fin m → Fin m) K_arm
      hKarm_cpt hKarm_small hKarm_meet
  -- Step 5: For each `i`, choose `a i ≤ a₀ i` so compact annulus `K_ann i` avoids BOTH 1D arcs.
  have hDockArc_clear (i : Fin m) : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F_dock i (WithLp.toLp 2 ![t, 0, 0, 0]) ≠ (G.C x).disc.core (u i).1 := by
    intro t ht hEq
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have h0 : Φ_tube i (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C x).disc.core (u i).1 := hTube0 (p_i i)
      have hs : Φ_tube i (WithLp.toLp 2 ![s_dock i, 0, 0, 0]) = F_dock i (WithLp.toLp 2 ![0, 0, 0, 0]) := by
        dsimp only [F_dock]; rw [hFd0 i]
        dsimp only [Φ_tube]; rw [Function.comp_apply, hΨ_axis (p_i i) (s_dock i)]
        have hcore := ((G.C (Sel.partner x (u i)).1).disc.extMap_eq
          (⟨(Sel.partner x (u i)).2.1 + (s_dock i * t_max (p_i i)) • d_ch (Sel.partner x (u i)).1,
            mem_closedBall_zero_iff.mpr (hu_dock i).le⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
        have hcast : ∀ (y₁ y₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hy : y₁ = y₂) (q : ClosedD2),
            (G.C y₁).disc.core q = (G.C y₂).disc.core q := fun _ _ hy _ => by subst hy; rfl
        exact hcore.trans (hcast _ _ (hy_eq i) _)
      have hInj := hΦ_inj (p_i i)
        (Metric.self_subset_thickening (hε_t (p_i i)) K_seg ⟨⟨(hs_pos i).le, (hs_lt1 i).le⟩, rfl, rfl, rfl⟩)
        (Metric.self_subset_thickening (hε_t (p_i i)) K_seg ⟨⟨le_rfl, zero_le_one⟩, rfl, rfl, rfl⟩)
        (hs.trans (hEq.trans h0.symm))
      have h0eq : s_dock i = 0 := congrArg (fun q : Euc4 => q 0) hInj
      linarith [hs_pos i]
    · exact hαe_pt i (r_dock i) ⟨lt_of_le_of_lt (le_max_left _ _) (hr_max i), hr_lt1 i⟩
        (θ₀ i) t ⟨ht0, ht.2⟩ hEq
  have hAnn_rad (i : Fin m) : ∃ a_i : ℝ, 0 < a_i ∧ a_i ≤ a₀ i ∧
      (∀ q : ClosedD2, a_i / 2 ≤ ‖q.1 - (u i).1.1‖ → ‖q.1 - (u i).1.1‖ ≤ a_i →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, F_dock i (WithLp.toLp 2 ![t, 0, 0, 0]) ≠ (G.C x).disc.core q) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (s_dock i), Φ_tube i (WithLp.toLp 2 ![s, 0, 0, 0]) ≠ (G.C x).disc.core q)) := by
    let K_d : Set M := (fun t : ℝ => F_dock i (WithLp.toLp 2 ![t, 0, 0, 0])) '' Set.Icc 0 1
    have hKd_cpt : IsCompact K_d := by
      have hseg : Continuous (fun t : ℝ => (WithLp.toLp 2 ![t, 0, 0, 0] : Euc4)) :=
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
          (continuous_pi fun k => by fin_cases k; exact continuous_id; all_goals exact continuous_const)
      have hKd_eq : K_d = F_dock i '' ((fun t : ℝ => (WithLp.toLp 2 ![t, 0, 0, 0] : Euc4)) '' Set.Icc 0 1) :=
        Set.image_comp (F_dock i) (fun t : ℝ => (WithLp.toLp 2 ![t, 0, 0, 0] : Euc4)) (Set.Icc 0 1)
      rw [hKd_eq]
      refine (isCompact_Icc.image hseg).image_of_continuousOn ((hFd_cd i).continuousOn.mono ?_)
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨⟨by change -(δ_dock i) < t; linarith [ht.1, hδ_pos i],
        by change t < 1 + δ_dock i; linarith [ht.2, hδ_pos i]⟩, ?_, ?_, ?_⟩ <;> simpa using hδ_pos i
    have hu_not_Kd : (G.C x).disc.core (u i).1 ∉ K_d := by
      rintro ⟨t, ht, hEq⟩; exact hDockArc_clear i t ht hEq
    have hOp_d : IsOpen (((G.C x).disc.core) ⁻¹' K_dᶜ) :=
      hKd_cpt.isClosed.isOpen_compl.preimage (G.C x).disc.core.continuous
    obtain ⟨a_d, ha_d0, ha_d⟩ := Metric.isOpen_iff.mp hOp_d (u i).1 hu_not_Kd
    -- Closed bad source set on `ClosedD2` for the chord `[0, s_dock i]`.
    let F_bad : Set ClosedD2 :=
      if hxy : x = y i then
        (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (G.C x).disc.core p.1 = (G.C x).disc.core p.2}) \ {(u i).1}
      else
        (Prod.fst '' {p : ClosedD2 × ClosedD2 | (G.C x).disc.core p.1 = (G.C (y i)).disc.core p.2}) \ {(u i).1}
    have hFbad_fin : F_bad.Finite := by
      dsimp only [F_bad]; split_ifs with hxy
      · exact ((G.self_fin x).image Prod.fst).subset sdiff_subset
      · exact ((G.pair_fin x (y i) hxy).image Prod.fst).subset sdiff_subset
    let Ch_src : Set (Euc 2) :=
      (fun s : ℝ => (Sel.partner x (u i)).2.1 + (s * t_max (p_i i)) • d_ch (Sel.partner x (u i)).1) '' Set.Icc 0 (s_dock i)
    have hCh_cpt : IsCompact Ch_src := isCompact_Icc.image
      (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
    let Z_src : Set (Euc 2) := (Subtype.val '' F_bad) ∪ (if x = y i then Ch_src else ∅)
    have hZsrc_cl : IsClosed Z_src :=
      (hFbad_fin.image Subtype.val).isClosed.union (by split_ifs; exact hCh_cpt.isClosed; exact isClosed_empty)
    have hu_not_Zsrc : (u i).1.1 ∉ Z_src := by
      rintro (⟨q, hq, hval⟩ | hch)
      · have hq_eq : q = (u i).1 := Subtype.ext hval
        subst hq_eq; dsimp only [F_bad] at hq; split_ifs at hq <;> exact hq.2 rfl
      · split_ifs at hch with hxy
        · rcases hch with ⟨s, hs, hsEq⟩
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simp only [zero_mul, zero_smul, add_zero] at hsEq
            have hp_eq : Sel.partner x (u i) = (x, (u i).1) :=
              Prod.ext ((hy_eq i).trans hxy.symm) (Subtype.ext hsEq)
            exact Sel.partner_ne x (u i) hp_eq.symm
          · have hΦs : Φ_tube i (WithLp.toLp 2 ![s, 0, 0, 0]) = (G.C x).disc.core (u i).1 := by
              dsimp only [Φ_tube]; rw [Function.comp_apply, hΨ_axis (p_i i) s]
              have hval : (Sel.partner x (u i)).2.1 + (s * t_max (p_i i)) • d_ch (Sel.partner x (u i)).1 = (u i).1.1 := hsEq
              rw [hval]
              have hcore := (G.C (Sel.partner x (u i)).1).disc.extMap_eq ((u i).1, ⟨0, mem_closedBall_self zero_le_one⟩)
              have hcast : ∀ (y₁ y₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hy : y₁ = y₂) (q : ClosedD2),
                  (G.C y₁).disc.core q = (G.C y₂).disc.core q := fun _ _ hy _ => by subst hy; rfl
              exact hcore.trans (hcast _ _ ((hy_eq i).trans hxy.symm) _)
            have hInj := hΦ_inj (p_i i)
              (Metric.self_subset_thickening (hε_t (p_i i)) K_seg ⟨⟨hs.1, hs.2.trans (hs_lt1 i).le⟩, rfl, rfl, rfl⟩)
              (Metric.self_subset_thickening (hε_t (p_i i)) K_seg ⟨⟨le_rfl, zero_le_one⟩, rfl, rfl, rfl⟩)
              (hΦs.trans (hTube0 (p_i i)).symm)
            have hseq : s = 0 := congrArg (fun q : Euc4 => q 0) hInj
            linarith
        · exact hch
    obtain ⟨a_c, ha_c0, ha_c⟩ := Metric.isOpen_iff.mp hZsrc_cl.isOpen_compl (u i).1.1 hu_not_Zsrc
    let a_i : ℝ := min (a₀ i) (min (a_d / 2) (a_c / 2))
    have hai0 : 0 < a_i := lt_min (ha₀_pos i) (lt_min (half_pos ha_d0) (half_pos ha_c0))
    refine ⟨a_i, hai0, min_le_left _ _, fun q hlo hhi => ⟨?_, ?_⟩⟩
    · intro t ht hEq
      have hq_dist : dist q (u i).1 < a_d := by
        change dist q.1 (u i).1.1 < a_d; rw [dist_eq_norm]
        exact hhi.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ha_d0))
      exact ha_d hq_dist ⟨t, ht, hEq⟩
    · intro s hs hEq
      have hq_ne : q ≠ (u i).1 := fun h => by subst h; rw [sub_self, norm_zero] at hlo; linarith
      have hq_notZ : q.1 ∉ Z_src := ha_c (by
        rw [mem_ball, dist_eq_norm]
        exact hhi.trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self ha_c0)))
      -- Express `Φ_tube i ![s, 0, 0, 0]` as `(G.C (y i)).disc.core v_s`.
      have hv_lt : ‖(Sel.partner x (u i)).2.1 + (s * t_max (p_i i)) • d_ch (Sel.partner x (u i)).1‖ < 1 := by
        have hv0_lt : ‖(Sel.partner x (u i)).2.1‖ < 1 :=
          (Sel.partner_lt_rcol x (u i)).trans (G.hr_col _).2
        have hs1 : s < 1 := hs.2.trans_lt (hs_lt1 i)
        have haff : (Sel.partner x (u i)).2.1 + (s * t_max (p_i i)) • d_ch (Sel.partner x (u i)).1 =
            (1 - s) • (Sel.partner x (u i)).2.1 + s • (w_att (p_i i)).1 := by
          rw [hw_att (p_i i), smul_add, smul_smul]; module
        rw [haff]
        have htri := norm_add_le ((1 - s) • (Sel.partner x (u i)).2.1) (s • (w_att (p_i i)).1)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs1.le), Real.norm_of_nonneg hs.1,
          mem_sphere_zero_iff_norm.mp (w_att (p_i i)).2, mul_one] at htri
        nlinarith
      let v_s : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr hv_lt.le⟩
      have hΦs_eq : Φ_tube i (WithLp.toLp 2 ![s, 0, 0, 0]) = (G.C (y i)).disc.core v_s := by
        dsimp only [Φ_tube]; rw [Function.comp_apply, hΨ_axis (p_i i) s]
        have hcore := (G.C (Sel.partner x (u i)).1).disc.extMap_eq (v_s, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcast : ∀ (y₁ y₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hy : y₁ = y₂) (q : ClosedD2),
            (G.C y₁).disc.core q = (G.C y₂).disc.core q := fun _ _ hy _ => by subst hy; rfl
        exact hcore.trans (hcast _ _ (hy_eq i) _)
      rw [hΦs_eq] at hEq
      by_cases hxy : x = y i
      · by_cases hqv : q = v_s
        · exact hq_notZ (Or.inr (by simp only [hxy, ite_true]; exact ⟨s, hs, hqv ▸ rfl⟩))
        · refine hq_notZ (Or.inl ⟨q, ?_, rfl⟩)
          dsimp only [F_bad]; simp only [hxy, dite_true]
          have hcore_eq : (G.C x).disc.core q = (G.C x).disc.core v_s := by
            have hcast : (G.C (y i)).disc.core v_s = (G.C x).disc.core v_s := by
              have := hxy.symm; subst this; rfl
            exact hEq.symm.trans hcast
          exact ⟨⟨(q, v_s), ⟨hqv, hcore_eq⟩, rfl⟩, hq_ne⟩
      · refine hq_notZ (Or.inl ⟨q, ?_, rfl⟩)
        dsimp only [F_bad]; simp only [hxy, dite_false]
        exact ⟨⟨(q, v_s), hEq.symm, rfl⟩, hq_ne⟩
  choose a ha_pos ha_le hAnn_arcs using hAnn_rad
  -- Step 6: Build obstacle-clear, `N_room`-contained, `K_ann`-disjoint supports `S_tot i` & diffeos `Φ_tot i`.
  have hBuild (i : Fin m) : ∃ (S_tot : Set M) (Φ_tot : SmoothDiffeo4D M),
      IsCompact S_tot ∧ S_tot ⊆ N_room ∧
      Disjoint S_tot (s2bZopen Qv S1 ∪ s2bZcore sep (y i)) ∧
      (∀ z : M, z ∉ S_tot → Φ_tot z = z) ∧
      (∀ q : ClosedD2, a i / 2 ≤ ‖q.1 - (u i).1.1‖ → ‖q.1 - (u i).1.1‖ ≤ a i → (G.C x).disc.core q ∉ S_tot) ∧
      Φ_tot ((G.C x).disc.core (u i).1) = F_dock i (WithLp.toLp 2 ![1, 0, 0, 0]) := by
    let Ann : Set ClosedD2 := {q : ClosedD2 | a i / 2 ≤ ‖q.1 - (u i).1.1‖ ∧ ‖q.1 - (u i).1.1‖ ≤ a i}
    have hAnn_cpt : IsCompact Ann :=
      ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
        (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact
    let K_ann : Set M := (G.C x).disc.core '' Ann
    have hKann_cl : IsClosed K_ann := (hAnn_cpt.image (G.C x).disc.core.continuous).isClosed
    -- Lift `Φ_dock` avoiding `K_ann`.
    obtain ⟨S_dock, Φ_dock, hSd_cpt, hSd_sub, hSd_disj, hSd_fix, _, hSd_slide⟩ :=
      swM1Donor05_preTip_docking_avoid_closed (hδ_pos i) (hUd_open i) (hFd_cd i) (hFd_bij i) (hFd_inj i)
        hKann_cl (fun t ht ⟨q, hq, hqEq⟩ => (hAnn_arcs i q hq.1 hq.2).1 t ht hqEq.symm)
    -- Shrink chord tube around `[0, s_dock i]` to avoid `s2bZopen Qv S1 ∪ K_ann ∪ N_roomᶜ`.
    have hZopen_cl : IsClosed (s2bZopen Qv S1) :=
      (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
        (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
        (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
    let δ_tip : ℝ := (1 - s_dock i) / 2
    have hδtip0 : 0 < δ_tip := half_pos (sub_pos.mpr (hs_lt1 i))
    have hδtip1 : δ_tip < 1 := by dsimp only [δ_tip]; linarith [hs_pos i]
    have hAxis_ok : ∀ s : ℝ, 0 ≤ s → s < 1 →
        Φ_tube i (WithLp.toLp 2 ![s, 0, 0, 0]) ∉ (s2bZopen Qv S1 ∪ N_roomᶜ) := by
      intro s hs0 hs1
      have hv_lt : ‖(Sel.partner x (u i)).2.1 + (s * t_max (p_i i)) • d_ch (Sel.partner x (u i)).1‖ < 1 := by
        have hv0_lt : ‖(Sel.partner x (u i)).2.1‖ < 1 :=
          (Sel.partner_lt_rcol x (u i)).trans (G.hr_col _).2
        have haff : (Sel.partner x (u i)).2.1 + (s * t_max (p_i i)) • d_ch (Sel.partner x (u i)).1 =
            (1 - s) • (Sel.partner x (u i)).2.1 + s • (w_att (p_i i)).1 := by
          rw [hw_att (p_i i), smul_add, smul_smul]; module
        rw [haff]
        have htri := norm_add_le ((1 - s) • (Sel.partner x (u i)).2.1) (s • (w_att (p_i i)).1)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs1.le), Real.norm_of_nonneg hs0,
          mem_sphere_zero_iff_norm.mp (w_att (p_i i)).2, mul_one] at htri
        nlinarith
      let v_s : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr hv_lt.le⟩
      have hΦs_eq : Φ_tube i (WithLp.toLp 2 ![s, 0, 0, 0]) = (G.C (y i)).disc.core v_s := by
        dsimp only [Φ_tube]; rw [Function.comp_apply, hΨ_axis (p_i i) s]
        have hcore := (G.C (Sel.partner x (u i)).1).disc.extMap_eq (v_s, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcast : ∀ (y₁ y₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hy : y₁ = y₂) (q : ClosedD2),
            (G.C y₁).disc.core q = (G.C y₂).disc.core q := fun _ _ hy _ => by subst hy; rfl
        exact hcore.trans (hcast _ _ (hy_eq i) _)
      rw [hΦs_eq]; rintro (hZo | hNc)
      · exact G.open_disj (y i) v_s (mem_ball_zero_iff.mpr hv_lt) hZo
      · exact hNc (hN_sub (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inl ⟨v_s, rfl⟩⟩))))
    obtain ⟨ε_int, hεi0, _, hthick_sub, hthick_disj⟩ :=
      swAlphaBody06_interior_subtube_avoid_closed (hε_t (p_i i)) hδtip0 hδtip1
        (hΦ_cd (p_i i)).continuousOn (hZopen_cl.union hN_open.isClosed_compl) hAxis_ok
    -- Also shrink around `[0, s_dock i] × {0}³` to avoid `K_ann` and lift `Φ_ch` via `SwV3BGlue_04A`.
    let K_ch0 : Set Euc4 := (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) '' Set.Icc 0 (s_dock i)
    have hKch0_cpt : IsCompact K_ch0 := isCompact_Icc.image <|
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
        (continuous_pi fun k => by fin_cases k; exact continuous_id; all_goals exact continuous_const)
    let U_ch_ok : Set Euc4 :=
      Metric.thickening ε_int {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) (1 - δ_tip) ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} ∩
        Φ_tube i ⁻¹' K_annᶜ
    have hUch_open : IsOpen U_ch_ok :=
      ((hΦ_cd (p_i i)).continuousOn.mono hthick_sub).isOpen_inter_preimage
        Metric.isOpen_thickening hKann_cl.isOpen_compl
    have hKch0_sub : K_ch0 ⊆ U_ch_ok := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨Metric.self_subset_thickening hεi0 _ ⟨⟨by change 0 ≤ s; exact hs.1,
        by change s ≤ 1 - δ_tip; dsimp only [δ_tip]; linarith [hs.2, hs_lt1 i]⟩, rfl, rfl, rfl⟩, ?_⟩
      rintro ⟨q, hq, hqEq⟩; exact (hAnn_arcs i q hq.1 hq.2).2 s hs hqEq.symm
    obtain ⟨ρ_ch, hρch0, hρch_sub⟩ := hKch0_cpt.exists_thickening_subset_open hUch_open hKch0_sub
    let η_c : ℝ := ρ_ch / 2
    have hηc0 : 0 < η_c := half_pos hρch0
    let K_ch : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Icc (-(η_c / 2)) (s_dock i + η_c / 2) ∧ z 1 ∈ Set.Icc (-(η_c / 2)) (η_c / 2) ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ η_c / 2}
    have hKch_sub : K_ch ⊆ U_ch_ok := fun z hz => by
      let t_cl : ℝ := min (s_dock i) (max 0 (z 0))
      have ht_mem : t_cl ∈ Set.Icc (0 : ℝ) (s_dock i) :=
        ⟨le_min (hs_pos i).le (le_max_left _ _), min_le_left _ _⟩
      have hd0 : |z 0 - t_cl| ≤ η_c / 2 := by
        rw [abs_le]; constructor <;> dsimp only [t_cl]
        · rcases le_total (z 0) 0 with h | h
          · rw [max_eq_left h, min_eq_right (hs_pos i).le]; linarith [hz.1.1, hηc0]
          · rw [max_eq_right h]; rcases le_total (s_dock i) (z 0) with h1 | h1
            · rw [min_eq_left h1]; linarith [hηc0]
            · rw [min_eq_right h1]; linarith [hηc0]
        · rcases le_total (z 0) 0 with h | h
          · rw [max_eq_left h, min_eq_right (hs_pos i).le]; linarith [hηc0]
          · rw [max_eq_right h]; rcases le_total (s_dock i) (z 0) with h1 | h1
            · rw [min_eq_left h1]; linarith [hz.1.2, hηc0]
            · rw [min_eq_right h1]; linarith [hηc0]
      have hd1 : |z 1| ≤ η_c / 2 := abs_le.mpr hz.2.1
      have hsq : ‖z - WithLp.toLp 2 ![t_cl, 0, 0, 0]‖ ^ 2 < ρ_ch ^ 2 := by
        have h23 : (z 2) ^ 2 + (z 3) ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [Real.norm_eq_abs]
        change |z 0 - t_cl| ^ 2 + |z 1 - 0| ^ 2 + |z 2 - 0| ^ 2 + |z 3 - 0| ^ 2 < ρ_ch ^ 2
        simp only [sub_zero, sq_abs]
        rw [← sq_abs (z 0 - t_cl), ← sq_abs (z 1), add_assoc, h23]
        have hηc_eq : η_c = ρ_ch / 2 := rfl
        nlinarith [abs_nonneg (z 0 - t_cl), abs_nonneg (z 1), norm_nonneg (euc4ToEuc2Prod z).2, hz.2.2, hρch0, hηc_eq]
      exact hρch_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨t_cl, ht_mem, rfl⟩,
        by rw [dist_eq_norm]; nlinarith [norm_nonneg (z - WithLp.toLp 2 ![t_cl, 0, 0, 0])]⟩)
    have hKch_eq : {z : Euc4 | z 0 ∈ Set.Icc ((0 : ℝ) - η_c / 4 - η_c / 4) (s_dock i + η_c / 4 + η_c / 4) ∧
        z 1 ∈ Set.Icc (-(η_c / 2)) (η_c / 2) ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ η_c / 2} = K_ch := by
      ext z; simp only [K_ch, mem_ofPred_eq, mem_Icc]; constructor <;> rintro ⟨⟨h0a, h0b⟩, h1, h2⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
    have hKch_U : K_ch ⊆ U_tube i := hKch_sub.trans (Set.inter_subset_left.trans hthick_sub)
    obtain ⟨Φ_ch, hCh_fix, _, hCh_slide⟩ := swV3BGlue04_guidedTube_slide_diffeo Metric.isOpen_thickening
      (hΦ_cd (p_i i)) (hΦ_bij (p_i i)) (hΦ_inj (p_i i))
      (s₀ := 0) (s₁ := s_dock i) (r_t := η_c / 4) (δ_t := η_c / 4) (r_s := η_c / 2) (r_in := η_c / 4) (r_out := η_c / 2)
      (hs_pos i) (by positivity) (by positivity) (by positivity) (by positivity) (by linarith [hηc0]) (hKch_eq ▸ hKch_U)
    let S_ch : Set M := Φ_tube i '' K_ch
    have hSch_cpt : IsCompact S_ch :=
      swM1Donor05_isCompact_slideBox.image_of_continuousOn ((hΦ_cd (p_i i)).continuousOn.mono hKch_U)
    have hCh_open_sub : {z : Euc4 | z 0 ∈ Set.Ioo ((0 : ℝ) - η_c / 4 - η_c / 4) (s_dock i + η_c / 4 + η_c / 4) ∧
        z 1 ∈ Set.Ioo (-(η_c / 2)) (η_c / 2) ∧ ‖(euc4ToEuc2Prod z).2‖ < η_c / 2} ⊆ K_ch := fun z hz =>
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨hz.2.1.1.le, hz.2.1.2.le⟩, hz.2.2.le⟩
    -- Check `S_dock ⊆ K_arm i ⊆ N_room`.
    have hSd_N : S_dock ⊆ N_room := by
      rintro _ hmem
      rcases hSd_sub hmem with ⟨z, hz, rfl⟩
      apply hN_sub; right; apply Set.mem_iUnion.mpr; refine ⟨i, ?_⟩
      have hbd : |z 0| ≤ 9 / 8 := abs_le.mpr ⟨by linarith [hz.1.1, hδ_le i], by linarith [hz.1.2, hδ_le i]⟩
      have hr_pos : 0 < r_dock i + z 2 := by linarith [lt_of_le_of_lt (le_max_left _ _) (hr_max i), (abs_lt.mp hz.2.2.1).1, hδ_le i]
      have hr_le1 : r_dock i + z 2 ≤ 1 + 1 / 8 := by linarith [hr_lt1 i, (abs_lt.mp hz.2.2.1).2, hδ_le i]
      have hu_n : ‖euc4FstCLM (euc2ProdToEuc4 ((r_dock i + z 2) • rotAngle2D (θ₀ i + z 3) torusBaseE0,
          WithLp.toLp 2 ![0 * z 0 + (1 / 8 : ℝ) * Real.sin (Real.pi * z 0) + z 1,
            -(8 * α_y i) * (1 - z 0) + -(8 * α_end i) * z 0]))‖ ≤ 2 := by
        simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D]
        have : ‖torusBaseE0‖ = 1 := by simp [torusBaseE0, EuclideanSpace.norm_eq]
        rw [this, mul_one]; linarith
      dsimp only [K_arm, F_dock, swM1Donor04DockChart, swM1Donor04DockModel]
      exact ⟨_, childALead09_swarmMeridianBExt_mem_closedBall4 hu_n, rfl⟩
    refine ⟨S_ch ∪ S_dock, Φ_ch.trans Φ_dock, hSch_cpt.union hSd_cpt, union_subset ?_ hSd_N,
      Disjoint.union_left ?_ ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hno := disjoint_left.mp hthick_disj ⟨z, (hKch_sub hz).1, rfl⟩
      exact not_not.mp fun h => hno (Or.inr h)
    · refine Disjoint.union_right ?_ ?_
      · exact hthick_disj.mono (Set.image_mono (hKch_sub.trans Set.inter_subset_left)) subset_union_left
      · have hzc := hTube_Zcore (p_i i)
        have hcast : s2bZcore sep (Sel.partner x (u i)).1 = s2bZcore sep (y i) := congrArg (s2bZcore sep) (hy_eq i)
        rw [hcast] at hzc
        exact hzc.mono_left (Set.image_mono hKch_U)
    · rw [Set.disjoint_left]; rintro _ hmem (hZo | hZc)
      · rcases hSd_sub hmem with ⟨z, hz, rfl⟩; exact (hFd_clear i z hz).2.2.1 hZo
      · rcases hSd_sub hmem with ⟨z, hz, rfl⟩; exact (hFd_clear i z hz).2.2.2.1 hZc
    · intro z hz
      change Φ_dock (Φ_ch z) = z
      rw [hCh_fix z (fun h => hz (Or.inl (Set.image_mono hCh_open_sub h))), hSd_fix z (fun h => hz (Or.inr h))]
    · intro q hlo hhi hmem
      rcases hmem with ⟨z, hz, hzEq⟩ | hmem_d
      · exact (hKch_sub hz).2 ⟨q, ⟨hlo, hhi⟩, hzEq.symm⟩
      · exact disjoint_left.mp hSd_disj hmem_d ⟨q, ⟨hlo, hhi⟩, rfl⟩
    · change Φ_dock (Φ_ch ((G.C x).disc.core (u i).1)) = _
      have h0 : Φ_tube i (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C x).disc.core (u i).1 := hTube0 (p_i i)
      have hsl := hCh_slide 0 0 0 (by simp; positivity) (by simp; positivity) (by simp; positivity)
      simp only [add_zero, PiLp.zero_apply] at hsl
      have hs_eq : Φ_tube i (WithLp.toLp 2 ![s_dock i, 0, 0, 0]) = F_dock i (WithLp.toLp 2 ![0, 0, 0, 0]) := by
        dsimp only [F_dock]; rw [hFd0 i]; dsimp only [Φ_tube]; rw [Function.comp_apply, hΨ_axis (p_i i) (s_dock i)]
        have hcore := (G.C (Sel.partner x (u i)).1).disc.extMap_eq
          (⟨(Sel.partner x (u i)).2.1 + (s_dock i * t_max (p_i i)) • d_ch (Sel.partner x (u i)).1,
            mem_closedBall_zero_iff.mpr (hu_dock i).le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcast : ∀ (y₁ y₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hy : y₁ = y₂) (q : ClosedD2),
            (G.C y₁).disc.core q = (G.C y₂).disc.core q := fun _ _ hy _ => by subst hy; rfl
        exact hcore.trans (hcast _ _ (hy_eq i) _)
      rw [← h0, hsl]
      change Φ_dock (Φ_tube i (WithLp.toLp 2 ![s_dock i, 0, 0, 0])) = F_dock i (WithLp.toLp 2 ![1, 0, 0, 0])
      rw [hs_eq, hSd_slide]
  choose S_tot Φ_tot hStot_cpt hStot_N hStot_Z hStot_fix hStot_ann hStot_push using hBuild
  -- Step 7: Apply `CdxSolV3B_16.cdxSolV3B_source_local_fullFrame_push` once across all `Fin m`!
  have hsub_a (i : Fin m) : closedBall (u i).1.1 (2 * a i) ⊆ ball (0 : Euc 2) (G.r_col x) :=
    (closedBall_subset_closedBall (by linarith [ha_le i])).trans (hsub_a₀ i)
  have hdis_a : Pairwise fun i j =>
      Disjoint (closedBall (u i).1.1 (2 * a i)) (closedBall (u j).1.1 (2 * a j)) := fun i j hij =>
    (hdis_a₀ hij).mono (closedBall_subset_closedBall (by linarith [ha_le i]))
      (closedBall_subset_closedBall (by linarith [ha_le j]))
  have hStot_obs (i : Fin m) :
      Disjoint (S_tot i) (swBBPush06ParBranchP1Obs sep x ∪ v6StepDKbB Qv ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x).map) :=
    (hStot_Z i).mono_right (swM1Donor05_P1Obs_union_v6_sub_s2bZ sep x (y i))
  obtain ⟨D, _, _, _, hCore_in, hCore_out, hFr_out, hRange⟩ :=
    cdxSolV3B_source_local_fullFrame_push (G.C x) (fun i => (u i).1.1) a ha_pos
      (fun i => ball_subset_closedBall.trans ((hsub_a i).trans (ball_subset_ball (G.hr_col x).2.le)))
      (fun i j hij => (hdis_a hij).mono ball_subset_closedBall ball_subset_closedBall)
      S_tot Φ_tot (fun i => (hStot_cpt i).isClosed)
      (fun i => (hStot_obs i).mono_right (union_subset
        (subset_union_right.trans subset_union_left) subset_union_right))
      hStot_fix hStot_ann (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨D, a, α_end, r_dock, θ₀, S_tot,
    fun i => ⟨ha_pos i, hsub_a i⟩, hdis_a, ?_, ?_,
    fun i => ⟨hαe0 i, hαe_half i, hαe_cap i, hαe_ex i⟩,
    fun i => ⟨hr_max i, hr_lt1 i⟩,
    fun i e => ?_, hFr_out, hCore_out, ?_,
    fun i => ⟨hStot_cpt i, hStot_obs i⟩, hRange, ?_, ?_⟩
  · intro i v hv hmem
    have hv_ne : e_sel.symm (u i) ≠ e_sel.symm v := fun h => hv i (e_sel.symm.injective h)
    exact disjoint_left.mp (hdis₀ hv_ne)
      (by simpa only [a₀, Equiv.apply_symm_apply] using closedBall_subset_closedBall (by linarith [ha_le i]) hmem)
      (by simpa only [Equiv.apply_symm_apply] using mem_closedBall_self (by linarith [(hr₀ (e_sel.symm v)).1]))
  · intro i z w hz hmem
    exact hret_a₀ i z w hz (closedBall_subset_closedBall (by linarith [ha_le i]) hmem)
  · rw [hCore_in i (u i).1 (by rw [sub_self, norm_zero]; exact ha_pos i), hStot_push i]
    exact hFd1 i e
  · intro p hp
    refine hFr_out p fun i => le_of_not_gt fun hlt => ?_
    have hmem : p.1.1 ∈ ball (0 : Euc 2) (G.r_col x) := hsub_a i (mem_closedBall_iff_norm.mpr hlt.le)
    linarith [mem_ball_zero_iff.mp hmem]
  · exact hN_diam.mono (hRange.trans (union_subset
      (subset_union_left.trans (subset_union_left.trans hN_sub)) (iUnion_subset hStot_N)))
  · intro q hq hmem
    by_cases hh : ∃ i, ‖q.1 - (u i).1.1‖ < a i
    · obtain ⟨i, hi⟩ := hh
      rw [hCore_in i q hi] at hmem
      have hfix_v6 : Φ_tot i (Φ_tot i ((G.C x).disc.core q)) = Φ_tot i ((G.C x).disc.core q) :=
        hStot_fix i _ (disjoint_right.mp ((hStot_obs i).mono_right
          (subset_union_right.trans (subset_union_left.trans subset_union_left))) hmem)
      have hEq := (Φ_tot i).injective hfix_v6
      rw [hEq] at hmem
      rcases Set.mem_iUnion.mp hmem with ⟨l, hl⟩
      exact G.open_disj x q (mem_ball_zero_iff.mpr hq)
        (Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inr hl⟩)))))
    · rw [hCore_out q (fun i => le_of_not_gt fun hi => hh ⟨i, hi⟩)] at hmem
      rcases Set.mem_iUnion.mp hmem with ⟨l, hl⟩
      exact G.open_disj x q (mem_ball_zero_iff.mpr hq)
        (Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inr hl⟩)))))

end MultiCrossingBPartnerPushCap

#print axioms swM1Donor05_P1Obs_union_v6_sub_s2bZ
#print axioms swM1Donor05_dockTube_slide_diffeo
#print axioms swM1Donor05_preTip_docking_avoid_closed
#print axioms swM1Donor05_cleanOffset_avoid_finite_and_point
#print axioms swM1Donor05_multiCrossing_BPartner_sourceLocal_preWall_cap

end Poincare4DModern.Core
