import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney11_Stage3To07_Part2A_WholeFamilyAndCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney10B1_SubdiscPipeAndPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B1_CrossGeneric4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_Helpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 14 — Module 00A: Fine-Scale Radius Budget & Shrunk-Collar Pre-Clean Bundle

Builds the foundational fine-scale Stage 3 pre-clean substrate:
1. **Fine-Scale Control Radius Budget**:
   - `swarmW14_fineStage3_star_union`: any `p1aPreparedDiscWhitneyRadius x`-small carrier augmented
     by Casson pieces meeting it has control diameter `p1aFineStage3Radius x` (preserving two full
     `chainControlRadius · 3` levels of headroom inside `x`).
   - `swarmW14_fine_star_le_petal` & `swarmW14_twoStage_star_le_self`: two-level star unions of
     `p1aFineStage3Radius x`-small sets fit strictly inside `x`.
2. **Concentric Rescaled Corner & Slip Charts** (`swarmW14RescaleChart`, `swarmW14RescaleTransverseChart`):
   - From `B11 : SwarmW11PreStage3Bundle A`, constructs concentric charts `cornerChart k` (scale
     `s_k`, radius `(9/2) * s_k`) and `slipChart k` (scale `(7/4) * s_k`, radius `8 * s_k`), BOTH
     contained inside `(B11.cornerChart k).chart.scaledEmbed '' closedBall 0 2` so BOTH inherit
     `closedBall 0 4` quarter-plane normal form, `obs_iff`, `no_other_dp`, `CF.Z_fill` disjointness,
     and foreign-Whitney disjointness, while fitting strictly inside the open strip boxes.
3. **Shrunk-Collar Pre-Clean Bundle (`SwarmW14PreCleanBundle`)**:
   - Shrinks `col` via `swarmW04H_thinF_exists_collarData_of_wholeFamily` so `col.outerCollar k` is
     disjoint from `B11.CF.Z_fill`, disjoint from `cliffordTubularNhd 1` and raw meridians of BOTH
     `cornerChart k` and `slipChart k`, and satisfies `col_sub_lens_coreParam`.
   - Builds `excision` and raw inner discs `D₀ k` inheriting `D₀_GP0` and `D₀_hits_in_subLens`.

All declarations use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Fine-Scale Control-Radius Budget -/

section FineRadiusBudget

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- `p1aPreparedCassonRadius x ≤ chainControlRadius (p1aPreparedDiscWhitneyRadius x) 2`. -/
lemma swarmW14_casson_le_discW_chain2 (x : ControlRadius) (t : HalfLine) :
    p1aPreparedCassonRadius x t ≤
      chainControlRadius (p1aPreparedDiscWhitneyRadius x) 2 (by omega) t :=
  stage3WhitneySourceRadius_le_twoHop (p1aPreparedDiscWhitneyRadius x) t

/-- `p1aPreparedCassonRadius x ≤ p1aPreparedDiscWhitneyRadius x`. -/
lemma swarmW14_casson_le_discW (x : ControlRadius) (t : HalfLine) :
    p1aPreparedCassonRadius x t ≤ p1aPreparedDiscWhitneyRadius x t :=
  (swarmW14_casson_le_discW_chain2 x t).trans (chainControlRadius_le_self _ (by omega) t)

/-- `p1aPreparedDiscWhitneyRadius x ≤ p1aFineStage3Radius x`. -/
lemma swarmW14_discW_le_fine (x : ControlRadius) (t : HalfLine) :
    p1aPreparedDiscWhitneyRadius x t ≤ p1aFineStage3Radius x t :=
  chainControlRadius_le_self (p1aFineStage3Radius x) (by omega) t

/-- `p1aFineStage3Radius x ≤ x`. -/
lemma swarmW14_fine_le_self (x : ControlRadius) (t : HalfLine) :
    p1aFineStage3Radius x t ≤ x t :=
  (p1aFineStage3Radius_le_pipe x t).trans
    ((chainControlRadius_le_self _ (by omega) t).trans
      (chainControlRadius_le_self _ (by omega) t))

/-- Two overlapping `chainControlRadius ε 2`-small sets have `ε`-small union. -/
private lemma swarmW14_hasControlDiameter_union_two {M' : Type*} {r' : M' → HalfLine}
    {ε : ControlRadius} {A B : Set M'}
    (hA : HasControlDiameter r' (chainControlRadius ε 2 (by omega)) A)
    (hB : HasControlDiameter r' (chainControlRadius ε 2 (by omega)) B)
    (hmeet : (A ∩ B).Nonempty) :
    HasControlDiameter r' ε (A ∪ B) := by
  obtain ⟨m, hmA, hmB⟩ := hmeet
  refine hasControlDiameter_of_chain (by omega : 1 ≤ 2) fun x hx y hy => ?_
  refine ⟨![x, m, y], rfl, rfl, fun i => ?_⟩
  fin_cases i
  · rcases hx with hxA | hxB
    · exact hA x hxA m hmA
    · exact hB x hxB m hmB
  · rcases hy with hyA | hyB
    · exact hA m hmA y hyA
    · exact hB m hmB y hyB

/-- **Fine-Scale Whitney Radius Budget**: A `p1aPreparedDiscWhitneyRadius x`-small carrier `X`
augmented by Casson disc+dual pairs meeting `X` has control diameter `p1aFineStage3Radius x`. -/
theorem swarmW14_fineStage3_star_union {δ_geom : ControlRadius} {x : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius x)) {X : Set M}
    (hX : HasControlDiameter r (p1aPreparedDiscWhitneyRadius x) X) {I : Set ι}
    (hI : ∀ l ∈ I, (Set.range (A.F l).framing ∩ X).Nonempty) {S : Set M}
    (hS : S ⊆ X ∪ ⋃ l ∈ I, (Set.range (A.F l).framing ∪ Set.range (A.G l).framing)) :
    HasControlDiameter r (p1aFineStage3Radius x) S := by
  have hB : ∀ l : ι, HasControlDiameter r (p1aPreparedDiscWhitneyRadius x)
      (Set.range (A.F l).framing ∪ Set.range (A.G l).framing) := fun l => by
    have hF2 := hasControlDiameter_mono_radius (swarmW14_casson_le_discW_chain2 x) (A.F_small l)
    have hG2 := hasControlDiameter_mono_radius (swarmW14_casson_le_discW_chain2 x) (A.G_small l)
    exact swarmW14_hasControlDiameter_union_two hF2 hG2 (by
      obtain ⟨y, u, h⟩ := A.diag l
      exact ⟨(A.F l).core y, (A.F l).range_core_subset ⟨y, rfl⟩,
        h ▸ (A.G l).range_core_subset ⟨u, rfl⟩⟩)
  have hstar := hasControlDiameter_star_union (ε := p1aFineStage3Radius x) (A := X)
    (B := fun l : I => Set.range (A.F l.1).framing ∪ Set.range (A.G l.1).framing)
    hX (fun l => hB l.1)
    (fun l => by
      obtain ⟨m, hm1, hm2⟩ := hI l.1 l.2
      exact ⟨m, hm2, Or.inl hm1⟩)
  refine hstar.mono fun v hv => ?_
  rcases hS hv with h | h
  · exact Or.inl h
  · obtain ⟨l, hl, hvl⟩ := mem_iUnion₂.mp h
    exact Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, hvl⟩)

end FineRadiusBudget

section FineRadiusBudgetPure

/-- A 1-stage star union of `p1aFineStage3Radius x`-small sets fits inside the petal radius
`chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius x)) 3`. -/
theorem swarmW14_fine_star_le_petal {M : Type*} {r : M → HalfLine} {x : ControlRadius} {J : Type*}
    {C : Set M} {B : J → Set M}
    (hC : HasControlDiameter r (p1aFineStage3Radius x) C)
    (hB : ∀ j, HasControlDiameter r (p1aFineStage3Radius x) (B j))
    (hMeet : ∀ j, (C ∩ B j).Nonempty) :
    HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius x)) 3 (by omega))
      (C ∪ ⋃ j, B j) :=
  hasControlDiameter_star_union hC hB hMeet

/-- **Two-Stage Star Union inside `x`**: A star union of petal-radius sets fits strictly inside `x`. -/
theorem swarmW14_twoStage_star_le_self {M : Type*} {r : M → HalfLine} {x : ControlRadius} {J : Type*}
    {C : Set M} {B : J → Set M}
    (hC : HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius x)) 3 (by omega)) C)
    (hB : ∀ j, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius x)) 3 (by omega)) (B j))
    (hMeet : ∀ j, (C ∩ B j).Nonempty) :
    HasControlDiameter r x (C ∪ ⋃ j, B j) := by
  have hstar := hasControlDiameter_star_union
    (ε := gropeHeightRaisingRadius (p1aRebasedOuterRadius x)) hC hB hMeet
  refine hasControlDiameter_mono_radius (fun t => ?_) hstar
  exact (gropeHeightRaisingRadius_le_self _ t).trans
    ((chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t)))

end FineRadiusBudgetPure

/-! ## Section 2: Concentric Rescaled Corner Charts & Shrunk-Collar Pre-Clean Bundle -/

section PreCleanBundle

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Rescale a `SmoothChart4D M K` by `(s_sc, s_rad)` relative to its original `scale`. -/
def swarmW14RescaleChart {K' : Set M} (C : SmoothChart4D M K')
    {s_sc s_rad : ℝ} (hs_sc : 0 < s_sc) (hs_rad : 0 < s_rad)
    (hsub : s_rad * C.scale ≤ C.radius) : SmoothChart4D M K' where
  e := C.e
  e_mem_atlas := C.e_mem_atlas
  center := C.center
  radius := s_rad * C.scale
  radius_pos := mul_pos hs_rad C.scale_pos
  scale := s_sc * C.scale
  scale_pos := mul_pos hs_sc C.scale_pos
  closedBall_subset_target :=
    (Metric.closedBall_subset_closedBall hsub).trans C.closedBall_subset_target
  disjoint_K := C.disjoint_K.mono_left (Set.image_mono (Metric.closedBall_subset_closedBall hsub))

omit [SecondCountableTopology M] in
lemma swarmW14RescaleChart_scaledEmbed {K' : Set M} (C : SmoothChart4D M K')
    {s_sc s_rad : ℝ} (hs_sc : 0 < s_sc) (hs_rad : 0 < s_rad)
    (hsub : s_rad * C.scale ≤ C.radius) (z : Euc4) :
    (swarmW14RescaleChart C hs_sc hs_rad hsub).scaledEmbed z = C.scaledEmbed (s_sc • z) := by
  simp only [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, swarmW14RescaleChart, smul_smul]
  rw [mul_comm s_sc C.scale]

omit [SecondCountableTopology M] in
lemma swarmW14RescaleChart_imgBall_eq {K' : Set M} (C : SmoothChart4D M K')
    {s_sc s_rad : ℝ} (hs_sc : 0 < s_sc) (hs_rad : 0 < s_rad)
    (hsub : s_rad * C.scale ≤ C.radius) :
    (swarmW14RescaleChart C hs_sc hs_rad hsub).imgBall =
      C.scaledEmbed '' Metric.closedBall (0 : Euc4) s_rad := by
  ext y; constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨C.scale⁻¹ • (w - C.center), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos C.scale_pos,
        inv_mul_le_iff₀ C.scale_pos, mul_comm]
      simpa [Metric.mem_closedBall, dist_eq_norm, swarmW14RescaleChart] using hw
    · simp [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, swarmW14RescaleChart, smul_smul,
        mul_inv_cancel₀ C.scale_pos.ne']
  · rintro ⟨z, hz, rfl⟩
    refine ⟨C.scaledAffine z, ?_, rfl⟩
    change dist (C.center + C.scale • z) C.center ≤ s_rad * C.scale
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos C.scale_pos,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) C.scale_pos.le

omit [SecondCountableTopology M] in
lemma swarmW14RescaleChart_imgBall_subset {K' : Set M} (C : SmoothChart4D M K')
    {s_sc s_rad : ℝ} (hs_sc : 0 < s_sc) (hs_rad : 0 < s_rad)
    (hsub : s_rad * C.scale ≤ C.radius) :
    (swarmW14RescaleChart C hs_sc hs_rad hsub).imgBall ⊆ C.imgBall :=
  Set.image_mono (Metric.closedBall_subset_closedBall hsub)

/-- Rescale a `SmoothTransverseChart` to `(s_sc, s_rad)` with `4 * s_sc < s_rad ≤ 4`. -/
def swarmW14RescaleTransverseChart {δ : ControlRadius} {A_set B_set : Set M} {p : M}
    (T : SmoothTransverseChart r δ K A_set B_set p)
    {s_sc s_rad : ℝ} (hs_sc : 0 < s_sc) (_hs_le1 : s_sc ≤ 1)
    (h4 : 4 * s_sc < s_rad) (hs_rad4 : s_rad ≤ 4) :
    SmoothTransverseChart r δ K A_set B_set p where
  chart := swarmW14RescaleChart T.chart hs_sc (by linarith)
    (by nlinarith [T.scale_four, T.chart.scale_pos])
  center_eq := by
    rw [swarmW14RescaleChart_scaledEmbed, smul_zero]; exact T.center_eq
  scale_four := by
    change 4 * (s_sc * T.chart.scale) < s_rad * T.chart.scale
    nlinarith [T.chart.scale_pos]
  imgBall_small := T.imgBall_small.mono (swarmW14RescaleChart_imgBall_subset _ _ _ _)
  planeA_subset := by
    rintro _ ⟨z, ⟨hzA, hz1⟩, rfl⟩
    rw [swarmW14RescaleChart_scaledEmbed]
    refine T.planeA_subset ⟨s_sc • z, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · simp [hzA.1]
    · simp [hzA.2]
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs_sc]
      nlinarith [mem_closedBall_zero_iff.mp hz1, norm_nonneg z]
  planeB_subset := by
    rintro _ ⟨z, ⟨hzB, hz1⟩, rfl⟩
    rw [swarmW14RescaleChart_scaledEmbed]
    refine T.planeB_subset ⟨s_sc • z, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · simp [hzB.1]
    · simp [hzB.2]
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs_sc]
      nlinarith [mem_closedBall_zero_iff.mp hz1, norm_nonneg z]

private lemma swarmW14_meridianNormalA_pos :
    0 < swarmMeridianNormalA 0 ∧ swarmMeridianNormalA 0 < 2 ∧
    0 < swarmMeridianNormalA 1 ∧ swarmMeridianNormalA 1 < 2 := by
  have h0 : swarmMeridianNormalA 0 = (1 + 1 / 64 : ℝ) * Real.cos (1 / 16) := by
    simp [swarmMeridianNormalA, rotAngle2D, torusBaseE0]
  have h1 : swarmMeridianNormalA 1 = (1 + 1 / 64 : ℝ) * Real.sin (1 / 16) := by
    simp [swarmMeridianNormalA, rotAngle2D, torusBaseE0]
  have hcos_pos : 0 < Real.cos (1 / 16) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 16 : ℝ))]
  have hcos_le : Real.cos (1 / 16) ≤ 1 := Real.cos_le_one _
  have hsin_pos : 0 < Real.sin (1 / 16) := by
    linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 16)]
  have hsin_le : Real.sin (1 / 16) ≤ 1 := Real.sin_le_one _
  rw [h0, h1]
  exact ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩

private lemma swarmW14_meridianNormalB_pos :
    0 < swarmMeridianNormalB 0 ∧ swarmMeridianNormalB 0 < 2 ∧
    0 < swarmMeridianNormalB 1 ∧ swarmMeridianNormalB 1 < 2 := by
  have h0 : swarmMeridianNormalB 0 = (1 - 1 / 64 : ℝ) * Real.cos (1 / 16) := by
    simp [swarmMeridianNormalB, rotAngle2D, torusBaseE0]
  have h1 : swarmMeridianNormalB 1 = (1 - 1 / 64 : ℝ) * Real.sin (1 / 16) := by
    simp [swarmMeridianNormalB, rotAngle2D, torusBaseE0]
  have hcos_pos : 0 < Real.cos (1 / 16) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 16 : ℝ))]
  have hcos_le : Real.cos (1 / 16) ≤ 1 := Real.cos_le_one _
  have hsin_pos : 0 < Real.sin (1 / 16) := by
    linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 16)]
  have hsin_le : Real.sin (1 / 16) ≤ 1 := Real.sin_le_one _
  rw [h0, h1]
  exact ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩

/-- Every point of `parabLens2D` lies in `(fun u => close2Psi2 r_old (close2RadU u)) '' ball 0 1`!
Consequently, every interior lens point `p ∈ parabLensInt2D` either lies in
`swarmW04GCoreParam r_old '' ClosedD2` or satisfies `swarmW04LensLift p = close2CollarEmbed r_old (u, 0)`
with `1/2 < ‖u‖ < 1` (i.e., lies in the open outer collar!). -/
lemma swarmW14_parabLens2D_subset_psi2_radU_ball {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    parabLens2D ⊆ (fun u : Euc 2 => close2Psi2 r_e (close2RadU u)) '' Metric.ball (0 : Euc 2) 1 := by
  let f : Euc 2 → Euc 2 := fun u => close2Psi2 r_e (close2RadU u)
  have hf_eq : ∀ u : Euc 2, f u = swarmW04GCoreParam r_e ((2 : ℝ) • u) := fun u => by
    unfold f swarmW04GCoreParam; rw [smul_smul]; norm_num
  have hf_cd : ContDiff ℝ ∞ f := (contDiff_close2Psi2 hr hr4).comp contDiff_close2RadU
  have hf_inj : Function.Injective f := (injective_close2Psi2 hr hr4).comp injective_close2RadU
  have hf_bij : ∀ u : Euc 2, Function.Bijective (fderiv ℝ f u) := fun u => by
    have h2 : f = fun v => swarmW04GCoreParam r_e ((2 : ℝ) • v) := funext hf_eq
    rw [h2]
    have hlin : HasFDerivAt (fun v : Euc 2 => (2 : ℝ) • v) ((2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) u :=
      (hasFDerivAt_id u).const_smul (2 : ℝ)
    have hcp := swarmW04G_bijective_fderiv_coreParam hr hr4 ((2 : ℝ) • u)
    have hcomp := hcp.1.hasFDerivAt.comp u hlin
    change Function.Bijective (fderiv ℝ (swarmW04GCoreParam r_e ∘ fun v : Euc 2 => (2 : ℝ) • v) u)
    rw [hcomp.fderiv]
    exact hcp.2.comp ⟨fun a b hab => smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0) hab,
      fun b => ⟨(1 / 2 : ℝ) • b, by simp [smul_smul]⟩⟩
  have hU_open : IsOpen (f '' Metric.ball (0 : Euc 2) 1) :=
    swarmW12_isOpen_image_of_contDiff_bij hf_cd hf_bij Metric.isOpen_ball
  have hK_closed : IsClosed (f '' Metric.closedBall (0 : Euc 2) 1) :=
    ((isCompact_closedBall (0 : Euc 2) 1).image hf_cd.continuous).isClosed
  -- Boundary `parabLensBdry2D` is contained in `f '' ball 0 1` via `swarmW10_parabLensBdry4D_subset_openCollarBox`
  have hbdry_sub : parabLensBdry2D ⊆ f '' Metric.ball (0 : Euc 2) 1 := by
    intro p hp
    have hp4 : swarmW04LensLift p ∈ parabLensBdry4D := ⟨rfl, rfl, hp.1, hp.2⟩
    obtain ⟨x, ⟨hxlo, hxhi, hxv⟩, hxEq⟩ := swarmW10_parabLensBdry4D_subset_openCollarBox hr hr4 hp4
    have h0 : close2CollarEmbed r_e x 0 = 0 := by rw [hxEq]; rfl
    have h3 : close2CollarEmbed r_e x 3 = 0 := by rw [hxEq]; rfl
    have hv0 : (euc4ToEuc2Prod x).2 = 0 := by
      have hσ : close2SigmaV r_e ≠ 0 := (close2Params_pos hr hr4).2.2.2.2.2.2.2.2.ne'
      have hrv0 : close2RadV close2EtaH (0 : Euc 2) = 0 := by simp [close2RadV]
      have h0' : close2SigmaV r_e * close2RadV close2EtaH (euc4ToEuc2Prod x).2 0 = 0 := by
        simpa [close2CollarEmbed, close2ToStraightW, close2Straighten] using h0
      have h3' : close2SigmaV r_e * close2RadV close2EtaH (euc4ToEuc2Prod x).2 1 = 0 := by
        simpa [close2CollarEmbed, close2ToStraightW, close2Straighten] using h3
      have hreq : close2RadV close2EtaH (euc4ToEuc2Prod x).2 = close2RadV close2EtaH 0 := by
        rw [hrv0]; ext i; fin_cases i
        · exact (mul_eq_zero.mp h0').resolve_left hσ
        · exact (mul_eq_zero.mp h3').resolve_left hσ
      exact injective_close2RadV close2EtaH_pos (by linarith [close2EtaH_le_const]) hreq
    refine ⟨(euc4ToEuc2Prod x).1, mem_ball_zero_iff.mpr hxhi, ?_⟩
    have hce_eq : close2CollarEmbed r_e x = swarmW04LensLift (f (euc4ToEuc2Prod x).1) := by
      have hv0' : close2RadV close2EtaH (euc4ToEuc2Prod x).2 = 0 := by rw [hv0]; simp [close2RadV]
      have hstr : close2ToStraightW x =
          mkEuc4 0 (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1) 0 := by
        unfold close2ToStraightW; rw [hv0']
        simpa using close2Straighten_eq_self_of_x0_zero (η := close2EtaH) close2EtaH_pos
          (by linarith [close2EtaH_le_const])
          (y := mkEuc4 0 (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1) 0) rfl
      have hw2 : (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2) =
          close2RadU (euc4ToEuc2Prod x).1 := by
        rw [hstr]; ext j; fin_cases j <;> rfl
      unfold close2CollarEmbed f; dsimp only; rw [hw2, hstr]
      ext i; fin_cases i <;> simp [mkEuc4, swarmW04LensLift]
    rw [hce_eq] at hxEq
    ext j; fin_cases j
    · exact congrArg (fun z : Euc4 => z 1) hxEq
    · exact congrArg (fun z : Euc4 => z 2) hxEq
  -- `f '' sphere 0 1` is disjoint from `parabLens2D`!
  have hS1_disj_bdry : Disjoint (f '' Metric.sphere (0 : Euc 2) 1) parabLensBdry2D := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hpb
    obtain ⟨v, hv, hEq⟩ := hbdry_sub hpb
    have huv : v = u := hf_inj hEq
    rw [huv] at hv
    linarith [mem_ball_zero_iff.mp hv, mem_sphere_zero_iff_norm.mp hu]
  -- Witness `u_* ∈ sphere 0 1` with `f u_* ∉ parabLens2D`
  let w_out : Euc 2 := WithLp.toLp 2 ![Real.sqrt (399 / 4), -(1 / 2 : ℝ)]
  have hw_out_norm : ‖w_out‖ = 10 := by
    have hsq : ‖w_out‖ ^ 2 = 10 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [w_out, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 399 / 4)]; norm_num
    nlinarith [norm_nonneg w_out]
  let u_star : Euc 2 := (1 / 10 : ℝ) • w_out
  have hu_star_mem : u_star ∈ Metric.sphere (0 : Euc 2) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
      hw_out_norm]; norm_num
  have hrad_star : close2RadU u_star = w_out := by
    unfold close2RadU
    have h1 : ‖u_star‖ = 1 := mem_sphere_zero_iff_norm.mp hu_star_mem
    have hsq : close2RadUB ≤ ‖u_star‖ ^ 2 := by rw [h1]; have := close2RadU_ab_bounds.2.2.1; nlinarith
    rw [close2RadUFactor_eq_ten hsq]; dsimp only [u_star]; rw [smul_smul]; norm_num
  have hfu_not_lens : f u_star ∉ parabLens2D := fun hmem => by
    have hF : (f u_star) 1 = (f u_star) 0 ^ 2 - 1 := by
      dsimp only [f]; rw [hrad_star]
      exact (close2Psi2_mem_sheetF_iff hr hr4 w_out).mpr (by simp [w_out]; norm_num)
    exact Set.disjoint_left.mp hS1_disj_bdry ⟨u_star, hu_star_mem, rfl⟩ ⟨hmem.1, Or.inl hF⟩
  have hS1_conn : IsConnected (f '' Metric.sphere (0 : Euc 2) 1) := by
    let γ : ℝ → Euc 2 := fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
    have hγ_cont : Continuous γ :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun j => by fin_cases j; exact Real.continuous_cos; exact Real.continuous_sin)
    have hγ_rng : γ '' Set.univ = Metric.sphere (0 : Euc 2) 1 := by
      ext v; constructor
      · rintro ⟨θ, -, rfl⟩
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖γ θ‖ ^ 2 = 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [γ, Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (γ θ)]
      · intro hv
        have hn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
        have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq v
          rw [hn, one_pow, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        let z : ℂ := ⟨v 0, v 1⟩
        have hz_norm : ‖z‖ = 1 := by
          have : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; simpa [z, sq] using hsq
          nlinarith [norm_nonneg z]
        have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
        refine ⟨Complex.arg z, trivial, ?_⟩
        ext j; fin_cases j
        · change Real.cos (Complex.arg z) = v 0
          rw [Complex.cos_arg hz0, hz_norm, div_one]
        · change Real.sin (Complex.arg z) = v 1
          rw [Complex.sin_arg, hz_norm, div_one]
    have hsph : IsConnected (Metric.sphere (0 : Euc 2) 1) := by
      rw [← hγ_rng]; exact isConnected_univ.image γ hγ_cont.continuousOn
    exact hsph.image f hf_cd.continuous.continuousOn
  have hInt_open : IsOpen parabLensInt2D :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      ((isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2))))
  have hLens_closed : IsClosed parabLens2D :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      ((isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2))))
  have hS1_disj_lens : Disjoint (f '' Metric.sphere (0 : Euc 2) 1) parabLens2D := by
    have hcov : f '' Metric.sphere (0 : Euc 2) 1 ⊆ parabLensInt2D ∪ parabLens2Dᶜ := fun p hp => by
      by_cases hl : p ∈ parabLens2D
      · left; by_contra hni
        have hpb : p ∈ parabLensBdry2D := by
          refine ⟨hl.1, ?_⟩
          by_contra hnot; push Not at hnot
          have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hl.2.1 (Ne.symm hnot.1)
          have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hl.2.2 hnot.2
          have h0 : |p 0| < 1 := by
            have : p 0 ^ 2 < 1 := by linarith
            rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0)]
          exact hni ⟨h0, h1, h2⟩
        exact Set.disjoint_left.mp hS1_disj_bdry hp hpb
      · exact Or.inr hl
    have hpre := hS1_conn.isPreconnected
    by_contra hnd
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨q, hqS, hqL⟩ := hnd
    have hqInt : q ∈ parabLensInt2D := (hcov hqS).resolve_right (fun h => h hqL)
    obtain ⟨z, _, hz1, hz2⟩ := hpre parabLensInt2D parabLens2Dᶜ hInt_open hLens_closed.isOpen_compl
      hcov ⟨q, hqS, hqInt⟩ ⟨f u_star, ⟨u_star, hu_star_mem, rfl⟩, hfu_not_lens⟩
    exact hz2 (parabLensInt2D_subset_parabLens2D hz1)
  -- Finally, `parabLens2D` is connected, contains `0 = f 0 ∈ f '' ball 0 1`, and avoids `f '' sphere 0 1`!
  have hLens_conn : IsConnected parabLens2D := by
    have hconv : Convex ℝ parabLens2D := by
      intro x hx y hy a b ha hb hab
      have h0 : |(a • x + b • y) 0| ≤ 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
          _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := by nlinarith [hx.1, hy.1]
          _ = 1 := by linarith
      have hsq : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
        have hb1 : b = 1 - a := by linarith
        subst hb1
        nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]
      refine ⟨h0, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · nlinarith [hx.2.1, hy.2.1, hsq, hab]
      · nlinarith [hx.2.2, hy.2.2, hsq, hab]
    exact hconv.isConnected ⟨0, by simp [parabLens2D]⟩
  have hcovL : parabLens2D ⊆ (f '' Metric.ball (0 : Euc 2) 1) ∪ (f '' Metric.closedBall (0 : Euc 2) 1)ᶜ := by
    intro p hp
    by_cases hcl : p ∈ f '' Metric.closedBall (0 : Euc 2) 1
    · left
      obtain ⟨u, hu, rfl⟩ := hcl
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hu) with hlt | heq
      · exact ⟨u, mem_ball_zero_iff.mpr hlt, rfl⟩
      · exact False.elim (Set.disjoint_left.mp hS1_disj_lens ⟨u, mem_sphere_zero_iff_norm.mpr heq, rfl⟩ hp)
    · exact Or.inr hcl
  have hf0 : (0 : Euc 2) ∈ f '' Metric.ball (0 : Euc 2) 1 := by
    refine ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩
    rw [hf_eq, smul_zero]; exact swarmW12_coreParam_zero hr hr4
  intro p hp
  by_contra hnot
  have hnot_cl : p ∈ (f '' Metric.closedBall (0 : Euc 2) 1)ᶜ := (hcovL hp).resolve_left hnot
  obtain ⟨z, _, hz1, hz2⟩ := hLens_conn.isPreconnected _ _ hU_open hK_closed.isOpen_compl hcovL
    ⟨0, by simp [parabLens2D], hf0⟩ ⟨p, hp, hnot_cl⟩
  exact hz2 (Set.image_mono Metric.ball_subset_closedBall hz1)

/-- Any point of `A.F i` landing in `B11.cornerChart k` at scaled coordinate `s_c • z`
(`‖z‖ ≤ 4`, `0 < s_c ≤ 1/2`, `16 * s_c * B11.ε_c k < min (F.ρ_c k) (stripMargin k side)`)
lies inside the tight strip rectangle `|w 0| ≤ 1/4 + 2 * s_c * ε_c`, `|w 1| ≤ 4 * s_c * ε_c`. -/
lemma swarmW14_rescaledCorner_mem_stripRect
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B11 : SwarmW11PreStage3Bundle A) (k : B11.F.D.κ)
    {s_c : ℝ} (hs0 : 0 < s_c) (hs_le : s_c ≤ 1 / 2)
    (hρ : 16 * (s_c * B11.ε_c k) < B11.F.ρ_c k)
    (hm : ∀ side, 16 * (s_c * B11.ε_c k) < B11.F.D.stripMargin k side)
    {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 4)
    {i : ι} {x : ClosedD2}
    (hx : (A.F i).core x = (B11.cornerChart k).chart.scaledEmbed (s_c • z)) :
    ∃ side : Bool, pairArcIndex A B11.F.D.pair (k, side) = i ∧
      1 / 4 - (5 / 4 : ℝ) * (s_c * B11.ε_c k) ≤ ((B11.F.D.stripMap k side).symm x.1) 0 ∧
      ((B11.F.D.stripMap k side).symm x.1) 0 ≤ 1 / 4 + (s_c * B11.ε_c k) ∧
      |((B11.F.D.stripMap k side).symm x.1) 1 - B11.F.D.stripY k side| ≤ 4 * (s_c * B11.ε_c k) := by
  let ε : ℝ := s_c * B11.ε_c k
  have hε0 : 0 < ε := mul_pos hs0 (B11.hε_c_pos k)
  have hε_le : ε ≤ 1 / 64 := by nlinarith [B11.hε_c_pos k, B11.hε_c_le k]
  have hsz4 : s_c • z ∈ Metric.closedBall (0 : Euc4) 4 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z]
  have hobs : (B11.cornerChart k).chart.scaledEmbed (s_c • z) ∈ stage3WhitneyObstacle P A.F :=
    hx ▸ Or.inr (mem_iUnion.mpr ⟨i, x, rfl⟩)
  have hAB : s_c • z ∈ PlaneA ∪ PlaneB := (B11.corner_obs_iff k (s_c • z) hsz4).mp hobs
  have hz_n : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
  have hcoord : ∀ j : Fin 4, |z j| ≤ 4 := fun j =>
    (Real.norm_eq_abs (z j) ▸ PiLp.norm_apply_le z j).trans hz_n
  have hsc_eq : (B11.cornerChart k).chart.scaledEmbed (s_c • z) =
      B11.F.Φ_col k (close2CornerEmbedUnit true (ε • z)) := by
    rw [B11.corner_scaledEmbed_eq k (s_c • z) hsz4, smul_smul, mul_comm (B11.ε_c k) s_c]
  have hresolve : ∀ (side : Bool) (u_st : Euc 2)
      (hu0_lo : 1 / 4 - (5 / 4 : ℝ) * ε ≤ u_st 0) (hu0_hi : u_st 0 ≤ 1 / 4 + ε)
      (hu1 : |u_st 1 - B11.F.D.stripY k side| ≤ 4 * ε),
      (A.F (pairArcIndex A B11.F.D.pair (k, side))).core
        ⟨B11.F.D.stripMap k side u_st,
          Metric.ball_subset_closedBall (B11.F.D.stripRect k side u_st
            (by rw [abs_le]; constructor <;> linarith [hm side, hu0_lo, hu0_hi, hε0, hε_le])
            (by linarith [hm side, hu1])).1⟩ =
        (B11.cornerChart k).chart.scaledEmbed (s_c • z) →
      ∃ s : Bool, pairArcIndex A B11.F.D.pair (k, s) = i ∧
        1 / 4 - (5 / 4 : ℝ) * ε ≤ ((B11.F.D.stripMap k s).symm x.1) 0 ∧
        ((B11.F.D.stripMap k s).symm x.1) 0 ≤ 1 / 4 + ε ∧
        |((B11.F.D.stripMap k s).symm x.1) 1 - B11.F.D.stripY k s| ≤ 4 * ε := by
    intro side u_st hu0_lo hu0_hi hu1 hEq_s
    let x_s : ClosedD2 := ⟨B11.F.D.stripMap k side u_st,
      Metric.ball_subset_closedBall (B11.F.D.stripRect k side u_st
        (by rw [abs_le]; constructor <;> linarith [hm side, hu0_lo, hu0_hi, hε0, hε_le])
        (by linarith [hm side, hu1])).1⟩
    by_cases hsz0 : s_c • z = 0
    · have h0_eq : (B11.cornerChart k).chart.scaledEmbed (s_c • z) =
          (A.F (B11.F.D.pair k).firstDisc).core ((B11.F.D.pair k).firstPoint true) := by
        rw [hsz0]; exact (B11.cornerChart k).center_eq
      rw [h0_eq] at hx
      by_cases h1 : (i, x) = ((B11.F.D.pair k).firstDisc, (B11.F.D.pair k).firstPoint true)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        have hh : B11.F.D.stripMap k true (WithLp.toLp 2 ![(1 / 4 : ℝ), B11.F.D.stripY k true]) =
            ((B11.F.D.pair k).firstPoint true : Euc 2) := B11.F.D.stripHi k true
        refine ⟨true, rfl, ?_, ?_, ?_⟩
        · rw [← hh, (B11.F.D.stripMap k true).symm_apply_apply]; change _ ≤ (1 / 4 : ℝ); linarith
        · rw [← hh, (B11.F.D.stripMap k true).symm_apply_apply]; change (1 / 4 : ℝ) ≤ _; linarith
        · rw [← hh, (B11.F.D.stripMap k true).symm_apply_apply]
          change |B11.F.D.stripY k true - B11.F.D.stripY k true| ≤ _
          rw [sub_self, abs_zero]; linarith
      · have h2 : (i, x) = ((B11.F.D.pair k).secondDisc, (B11.F.D.pair k).secondPoint true) := by
          by_contra h2ne
          exact A.no_triple
            (Sum.inl ((B11.F.D.pair k).firstDisc, (B11.F.D.pair k).firstPoint true))
            (Sum.inl ((B11.F.D.pair k).secondDisc, (B11.F.D.pair k).secondPoint true))
            (Sum.inl (i, x))
            (fun h => (B11.F.D.pair k).distinct true (Sum.inl_injective h))
            (fun h => h1 (Sum.inl_injective h).symm)
            (fun h => h2ne (Sum.inl_injective h).symm)
            ((B11.F.D.pair k).same_image true) hx.symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        have hh : B11.F.D.stripMap k false (WithLp.toLp 2 ![(1 / 4 : ℝ), B11.F.D.stripY k false]) =
            ((B11.F.D.pair k).secondPoint true : Euc 2) := B11.F.D.stripHi k false
        refine ⟨false, rfl, ?_, ?_, ?_⟩
        · rw [← hh, (B11.F.D.stripMap k false).symm_apply_apply]; change _ ≤ (1 / 4 : ℝ); linarith
        · rw [← hh, (B11.F.D.stripMap k false).symm_apply_apply]; change (1 / 4 : ℝ) ≤ _; linarith
        · rw [← hh, (B11.F.D.stripMap k false).symm_apply_apply]
          change |B11.F.D.stripY k false - B11.F.D.stripY k false| ≤ _
          rw [sub_self, abs_zero]; linarith
    · have hpair_eq : (pairArcIndex A B11.F.D.pair (k, side), x_s) = (i, x) := by
        by_contra hne
        exact B11.corner_no_other_dp k (s_c • z) hsz4 hsz0 _ _ _ _ hne hEq_s hx
      obtain ⟨hi, hx_eq⟩ := Prod.mk.inj hpair_eq
      refine ⟨side, hi, ?_, ?_, ?_⟩
      · rw [← hx_eq]; change _ ≤ ((B11.F.D.stripMap k side).symm (B11.F.D.stripMap k side u_st)) 0
        rw [(B11.F.D.stripMap k side).symm_apply_apply]; exact hu0_lo
      · rw [← hx_eq]; change ((B11.F.D.stripMap k side).symm (B11.F.D.stripMap k side u_st)) 0 ≤ _
        rw [(B11.F.D.stripMap k side).symm_apply_apply]; exact hu0_hi
      · rw [← hx_eq]
        change |((B11.F.D.stripMap k side).symm (B11.F.D.stripMap k side u_st)) 1 - B11.F.D.stripY k side| ≤ _
        rw [(B11.F.D.stripMap k side).symm_apply_apply]; exact hu1
  rcases hAB with hA | hB
  · have hz2 : z 2 = 0 := by
      have := hA.1; simp only [PiLp.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hs0.ne'
    have hz3 : z 3 = 0 := by
      have := hA.2; simp only [PiLp.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hs0.ne'
    set sF : ℝ := Real.sqrt (1 - ε * z 0)
    set tF : ℝ := ε * z 1
    have hεz0 : |ε * z 0| ≤ 4 * ε := by rw [abs_mul, abs_of_pos hε0]; nlinarith [hcoord 0]
    have hrad : 1 / 2 ≤ 1 - ε * z 0 := by linarith [(abs_le.mp hεz0).2]
    have hsF_nn : 0 ≤ sF := Real.sqrt_nonneg _
    have hsF_lo : 1 - 5 * ε ≤ sF := by
      have hsq : (1 - 5 * ε) ^ 2 ≤ sF ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith [(abs_le.mp hεz0).2, hε0, hε_le]
      nlinarith
    have hsF_hi : sF ≤ 1 + 4 * ε := by
      have hsq : sF ^ 2 ≤ (1 + 4 * ε) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith [(abs_le.mp hεz0).1]
      nlinarith
    have hsF_le : |sF| ≤ 1 + 4 * ε := by rw [abs_of_nonneg hsF_nn]; exact hsF_hi
    have htF_le : |tF| ≤ 4 * ε := by rw [abs_mul, abs_of_pos hε0]; nlinarith [hcoord 1]
    have hpar : close2CornerEmbedUnit true (ε • z) = parabSheetF (WithLp.toLp 2 ![sF, tF]) := by
      apply euc4_ext
      · change ε * z 3 = 0; rw [hz3, mul_zero]
      · change (1 : ℝ) * Real.sqrt (1 - (ε * z 0 + ε * z 2)) = sF
        rw [hz2, mul_zero, add_zero, one_mul]
      · change ε * z 2 - ε * z 0 = sF ^ 2 - 1
        rw [hz2, mul_zero, zero_sub, Real.sq_sqrt (by linarith)]; ring
      · rfl
    let u_st : Euc 2 := stage3ArcAffine (B11.F.D.stripY k true) false (flipEuc2 (B11.F.orient k) (WithLp.toLp 2 ![sF, tF]))
    have hu0_eq : u_st 0 = sF / 4 := by dsimp only [u_st]; cases B11.F.orient k <;> simp [stage3ArcAffine, flipEuc2]
    have hu0_lo : 1 / 4 - (5 / 4 : ℝ) * ε ≤ u_st 0 := by rw [hu0_eq]; linarith
    have hu0_hi : u_st 0 ≤ 1 / 4 + ε := by rw [hu0_eq]; linarith
    have hu1 : |u_st 1 - B11.F.D.stripY k true| ≤ 4 * ε := by
      have h1 : u_st 1 - B11.F.D.stripY k true = if B11.F.orient k then -tF else tF := by
        dsimp only [u_st]; cases B11.F.orient k <;> simp [stage3ArcAffine, flipEuc2]
      rw [h1]; cases B11.F.orient k <;> simpa using htF_le
    refine hresolve true u_st hu0_lo hu0_hi hu1 ?_
    rw [hsc_eq, hpar, B11.F.Φ_F k sF tF (by linarith) (by linarith)]
    have hz4 : (WithLp.toLp 2 ![sF, tF, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![sF, tF], 0) := by
      ext j; fin_cases j <;> rfl
    unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap stage3StripBaseLift
    rw [hz4]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ((A.F (B11.F.D.pair k).firstDisc).extMap_eq (⟨B11.F.D.stripMap k true u_st, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  · have hz0 : z 0 = 0 := by
      have := hB.1; simp only [PiLp.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hs0.ne'
    have hz1 : z 1 = 0 := by
      have := hB.2; simp only [PiLp.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hs0.ne'
    set sG : ℝ := Real.sqrt (1 - ε * z 2)
    set tG : ℝ := ε * z 3
    have hεz2 : |ε * z 2| ≤ 4 * ε := by rw [abs_mul, abs_of_pos hε0]; nlinarith [hcoord 2]
    have hrad : 1 / 2 ≤ 1 - ε * z 2 := by linarith [(abs_le.mp hεz2).2]
    have hsG_nn : 0 ≤ sG := Real.sqrt_nonneg _
    have hsG_lo : 1 - 5 * ε ≤ sG := by
      have hsq : (1 - 5 * ε) ^ 2 ≤ sG ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith [(abs_le.mp hεz2).2, hε0, hε_le]
      nlinarith
    have hsG_hi : sG ≤ 1 + 4 * ε := by
      have hsq : sG ^ 2 ≤ (1 + 4 * ε) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith [(abs_le.mp hεz2).1]
      nlinarith
    have hsG_le : |sG| ≤ 1 + 4 * ε := by rw [abs_of_nonneg hsG_nn]; exact hsG_hi
    have htG_le : |tG| ≤ 4 * ε := by rw [abs_mul, abs_of_pos hε0]; nlinarith [hcoord 3]
    have hpar : close2CornerEmbedUnit true (ε • z) = parabSheetG (WithLp.toLp 2 ![tG, sG]) := by
      apply euc4_ext
      · rfl
      · change (1 : ℝ) * Real.sqrt (1 - (ε * z 0 + ε * z 2)) = sG
        rw [hz0, mul_zero, zero_add, one_mul]
      · change ε * z 2 - ε * z 0 = 1 - sG ^ 2
        rw [hz0, mul_zero, sub_zero, Real.sq_sqrt (by linarith)]; ring
      · change ε * z 1 = 0; rw [hz1, mul_zero]
    let u_st : Euc 2 := stage3ArcAffine (B11.F.D.stripY k false) true (WithLp.toLp 2 ![tG, sG])
    have hu0_eq : u_st 0 = sG / 4 := by simp [u_st, stage3ArcAffine]
    have hu0_lo : 1 / 4 - (5 / 4 : ℝ) * ε ≤ u_st 0 := by rw [hu0_eq]; linarith
    have hu0_hi : u_st 0 ≤ 1 / 4 + ε := by rw [hu0_eq]; linarith
    have hu1 : |u_st 1 - B11.F.D.stripY k false| ≤ 4 * ε := by
      have h1 : u_st 1 - B11.F.D.stripY k false = tG := by simp [u_st, stage3ArcAffine]
      rw [h1]; exact htG_le
    refine hresolve false u_st hu0_lo hu0_hi hu1 ?_
    rw [hsc_eq, hpar, B11.F.Φ_G k tG sG (by linarith) (by linarith)]
    have hz4 : (WithLp.toLp 2 ![tG, sG, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![tG, sG], 0) := by
      ext j; fin_cases j <;> rfl
    unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
    rw [hz4]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ((A.F (B11.F.D.pair k).secondDisc).extMap_eq (⟨B11.F.D.stripMap k false u_st, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm

/-- Compact symmetric-contraction shield region inside `Metric.closedBall (0 : Euc4) 2`
disjoint from `parabLensBdry4D`, containing `symModel ε η` (`ε ≤ 1/4, η ≤ 1/64`),
`symFlatMeridian{A,B} η_M` (`η_M ≤ 1/4`), ribbon push-off supports `K_rib_{A,B}`,
and ribbon homotopy regions `{z₀ ≤ -1/2, z₂ ≤ -3/32}` / `{z₂ ≤ -1/2, z₀ ≤ -3/32}`,
while strictly outside `Metric.closedBall (0 : Euc4) (2/7)`. -/
def swarmW14SymShieldSet : Set Euc4 :=
  {z : Euc4 | z ∈ Metric.closedBall (0 : Euc4) 2 ∧
    (z 0 ≤ -1 / 4 ∨ z 2 ≤ -1 / 4 ∨
      ((1 / 16 : ℝ) ≤ z 0 ^ 2 + z 1 ^ 2 ∧ (1 / 16 : ℝ) ≤ z 2 ^ 2 + z 3 ^ 2))}

/-- **Pre-Clean Fine-Scale Stage 3 Bundle** built on `B11 : SwarmW11PreStage3Bundle A`. -/
structure SwarmW14PreCleanBundle
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  B11 : SwarmW11PreStage3Bundle A
  s_c : B11.F.D.κ → ℝ
  hs_c_pos : ∀ k, 0 < s_c k
  hs_c_le : ∀ k, s_c k ≤ 1 / 16
  ε_c : B11.F.D.κ → ℝ
  hε_c_eq : ∀ k, ε_c k = s_c k * B11.ε_c k
  hε_c_ρc : ∀ k, 64 * ε_c k < B11.F.ρ_c k
  hε_c_margin : ∀ k side, 64 * ε_c k < B11.F.D.stripMargin k side
  cornerChart : ∀ k : B11.F.D.κ, SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
    (Set.range (A.F (B11.F.D.pair k).firstDisc).core)
    (Set.range (A.F (B11.F.D.pair k).secondDisc).core)
    ((A.F (B11.F.D.pair k).firstDisc).core ((B11.F.D.pair k).firstPoint true))
  slipChart : ∀ k : B11.F.D.κ, SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
    (Set.range (A.F (B11.F.D.pair k).firstDisc).core)
    (Set.range (A.F (B11.F.D.pair k).secondDisc).core)
    ((A.F (B11.F.D.pair k).firstDisc).core ((B11.F.D.pair k).firstPoint true))
  corner_scaledEmbed_eq : ∀ k (z : Euc4),
    (cornerChart k).chart.scaledEmbed z = (B11.cornerChart k).chart.scaledEmbed (((1 / 8 : ℝ) * s_c k) • z)
  slip_scaledEmbed_eq : ∀ k (z : Euc4),
    (slipChart k).chart.scaledEmbed z = (B11.cornerChart k).chart.scaledEmbed (((7 / 4 : ℝ) * s_c k) • z)
  corner_imgBall_eq : ∀ k,
    (cornerChart k).chart.imgBall =
      (B11.cornerChart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) ((9 / 16 : ℝ) * s_c k)
  slip_imgBall_eq : ∀ k,
    (slipChart k).chart.imgBall =
      (B11.cornerChart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) (8 * s_c k)
  corner_imgBall_sub_slip : ∀ k, (cornerChart k).chart.imgBall ⊆ (slipChart k).chart.imgBall
  slip_imgBall_sub_B11 : ∀ k,
    (slipChart k).chart.imgBall ⊆ (B11.cornerChart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2
  slip_imgBall_sub_B11_img : ∀ k, (slipChart k).chart.imgBall ⊆ (B11.cornerChart k).chart.imgBall
  col : SwarmW04HCollarData A
  hcol_D : col.D = B11.F.D
  hcol_N : ∀ k, col.N (hcol_D ▸ k) = B11.F.N k
  hcol_Φ : ∀ k, col.Φ_col (hcol_D ▸ k) = B11.F.Φ_col k
  hcol_orient : ∀ k, col.orient (hcol_D ▸ k) = B11.F.orient k
  hcol_r_e_lt_corner : ∀ k, col.r_e (hcol_D ▸ k) < ε_c k / 16
  hcol_r_e_lt_cor : ∀ k, col.r_e (hcol_D ▸ k) < ((1 / 8 : ℝ) * ε_c k) / 16
  hcol_r_e_le_top : ∀ k, col.r_e (hcol_D ▸ k) ≤ (B11.F.W k).r_top
  hcol_r_e_lt_δin : ∀ k, col.r_e (hcol_D ▸ k) < B11.δ_in k / 2
  hcol_collarExt_eq_W : ∀ k, ∀ z ∈ close2CollarDomain,
    col.collarExt (hcol_D ▸ k) z = (B11.F.W k).Ψ_W (close2CollarEmbed (col.r_e (hcol_D ▸ k)) z)
  hcol_disj_Z_fill : ∀ k, Disjoint (Set.range (col.outerCollar (hcol_D ▸ k)).collarMap) B11.CF.Z_fill
  hcol_disj_foreign_W : ∀ k l, k ≠ l →
    Disjoint (Set.range (col.outerCollar (hcol_D ▸ k)).collarMap) ((B11.F.W l).wCore '' parabLens2D)
  hcol_disj_own_subLens : ∀ k,
    Disjoint (Set.range (col.outerCollar (hcol_D ▸ k)).collarMap)
      ((B11.F.W k).wCore '' (lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8)))
  hcol_disj_corner_models : ∀ k l,
    Disjoint ((cornerChart k).chart.scaledEmbed ''
        (DiffTop.cliffordTubularNhd 1 ∪ Set.range swarmModelMeridianA.framing ∪
          Set.range swarmModelMeridianB.framing))
      (Set.range (col.outerCollar (hcol_D ▸ l)).collarMap)
  hcol_disj_slip_models : ∀ k l,
    Disjoint ((slipChart k).chart.scaledEmbed ''
        (DiffTop.cliffordTubularNhd 1 ∪ Set.range swarmModelMeridianA.framing ∪
          Set.range swarmModelMeridianB.framing))
      (Set.range (col.outerCollar (hcol_D ▸ l)).collarMap)
  hcol_disj_slip_symShield : ∀ k l,
    Disjoint ((slipChart k).chart.scaledEmbed '' swarmW14SymShieldSet)
      (Set.range (col.outerCollar (hcol_D ▸ l)).collarMap)
  hcol_sub_lens_coreParam : ∀ k,
    lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8) ⊆
      swarmW04GCoreParam (col.r_e (hcol_D ▸ k)) '' Metric.ball (0 : Euc 2) (3 / 8)
  δ_s : col.D.κ → Bool → ℝ
  hδ_s_pos : ∀ k side, 0 < δ_s k side
  hδ_s_lt : ∀ k side, δ_s k side < col.D.stripMargin k side / 2
  hδ_s_r1 : ∀ k side, col.r_e k ≤ δ_s k side / 2
  hδ_s_r2 : ∀ k side, (col.r_e k) ^ 2 ≤ (δ_s k side) ^ 3 / (2 * (1 / 4 + δ_s k side))
  hδ_s_avoid_dual : ∀ k side,
    (B11.CF.x₀ (pairArcIndex A col.D.pair (k, side))).1 ∉
      swarmW04HStripDiffeo col k side '' {w : Euc 2 | |w 0| ≤ 1 / 4 + δ_s k side ∧ |w 1| ≤ δ_s k side}
  hδ_s_avoid_subHits : ∀ k side (x : ClosedD2) (l : B11.F.D.κ),
    (A.F (pairArcIndex A col.D.pair (k, side))).core x ∈
      (B11.F.W l).wCore '' (lensInnerMap (B11.ε_lens l) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens l ^ 2 / 8)) →
    x.1 ∉ swarmW04HStripDiffeo col k side '' {w : Euc 2 | |w 0| ≤ 1 / 4 + δ_s k side ∧ |w 1| ≤ δ_s k side}
  hδ_s_lt_merA : ∀ k, δ_s (hcol_D ▸ k) false < ε_c k * swarmMeridianNormalA 1
  hδ_s_lt_merB : ∀ k, δ_s (hcol_D ▸ k) true < ε_c k * swarmMeridianNormalB 1
  hδ_s_lt_merA_cor : ∀ k, δ_s (hcol_D ▸ k) false < ((1 / 8 : ℝ) * ε_c k) * swarmMeridianNormalA 1
  hδ_s_lt_merB_cor : ∀ k, δ_s (hcol_D ▸ k) true < ((1 / 8 : ℝ) * ε_c k) * swarmMeridianNormalB 1
  R : SwarmW04HThinFReframedFamily col
  excision : P1ARelativeCollarExcision
    (fun k => (col.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
    (stage3WhitneyObstacle P A.F)
  b₀ : B11.F.D.κ → FramedDiskBoundary M K
  b₀_map_eq : ∀ k, (b₀ k).map = (col.b_W (hcol_D ▸ k)).map
  D₀ : ∀ k, CInfFramedDisc (b₀ k)
  D₀_core_eq : ∀ k (x : ClosedD2), (D₀ k).core x =
    (B11.F.W k).wCore (swarmW04GCoreParam (col.r_e (hcol_D ▸ k)) x)
  D₀_range_sub_W : ∀ k, Set.range (D₀ k).framing ⊆
    (B11.F.W k).Ψ_W '' Metric.thickening (B11.F.W k).r_W parabLens4D
  D₀_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D₀ k).extMap (handleToEuc4 p)) ∘ (D₀ k).extMap) (handleToEuc4 p))
  D₀_inner_match : ∀ k (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2),
    (col.outerCollar (hcol_D ▸ k)).collarMap p = (D₀ k).framing (preparedInnerHandle p hp)
  D₀_band_inj : ∀ k (p q : StandardHandle),
    (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ →
    (D₀ k).framing p = (D₀ k).framing q → p = q
  D₀_band_own_clear : ∀ k (p : StandardHandle),
    (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
    (D₀ k).framing p ∉ (col.outerCollar (hcol_D ▸ k)).collarMap '' outerCollarClosedHalf
  D₀_band_foreign_clear : ∀ k l, k ≠ l → ∀ p : StandardHandle,
    (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (D₀ k).framing p ∉ Set.range (col.outerCollar (hcol_D ▸ l)).collarMap
  D₀_band_eq_collarExt : ∀ k (p : StandardHandle),
    (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (D₀ k).framing p = col.collarExt (hcol_D ▸ k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2)))
  D₀_band_disj_own_subLens : ∀ k (p : StandardHandle),
    (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (D₀ k).framing p ∉
      (B11.F.W k).wCore '' (lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8))
  D₀_band_disj_foreign_W : ∀ k l, k ≠ l → ∀ (p : StandardHandle),
    (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (D₀ k).framing p ∉ (B11.F.W l).wCore '' parabLens2D
  D₀_band_disj_Z_fill : ∀ k (p : StandardHandle),
    (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (D₀ k).framing p ∉ B11.CF.Z_fill
  D₀_GP0 : ∀ k, SwarmW04EDiscGP0 A (D₀ k)
  D₀_hits_in_subLens : ∀ k (x : ClosedD2),
    ((∃ y : ClosedD2, y ≠ x ∧ (D₀ k).core x = (D₀ k).core y) ∨
     (D₀ k).core x ∈ (⋃ i, Set.range (A.F i).core) ∨
     (D₀ k).core x ∈ (⋃ i, Set.range (A.G i).core) ∨
     (∃ l : B11.F.D.κ, l ≠ k ∧ (D₀ k).core x ∈ (B11.F.W l).wCore '' parabLens2D)) →
    swarmW04GCoreParam (col.r_e (hcol_D ▸ k)) x ∈
      lensInnerMap (B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B11.ε_lens k ^ 2)

private lemma swarmW14_exists_model_sep {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 64) :
    ∃ δ_mod : ℝ, 0 < δ_mod ∧
      Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        ((fun z : Euc4 => close2CornerEmbedUnit true (ε • z)) ''
          (DiffTop.cliffordTubularNhd 1 ∪ Set.range swarmModelMeridianA.framing ∪
            Set.range swarmModelMeridianB.framing ∪ swarmW14SymShieldSet)) := by
  have : CompactSpace StandardHandle := inferInstance
  let K_tub : Set Euc4 :=
    {z : Euc4 | (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 +
      (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2}
  have hK_tub_sub4 : K_tub ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz => by
    change (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 +
      (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 at hz
    have h1 : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      linarith [sq_nonneg (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1), hz]
    have h2 : (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      linarith [sq_nonneg (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1), hz]
    have hr1 : Real.sqrt (z 0 ^ 2 + z 1 ^ 2) ≤ 3 / 2 := by nlinarith [Real.sqrt_nonneg (z 0 ^ 2 + z 1 ^ 2)]
    have hr2 : Real.sqrt (z 2 ^ 2 + z 3 ^ 2) ≤ 3 / 2 := by nlinarith [Real.sqrt_nonneg (z 2 ^ 2 + z 3 ^ 2)]
    have hs1 : z 0 ^ 2 + z 1 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ z 0 ^ 2 + z 1 ^ 2); nlinarith [Real.sqrt_nonneg (z 0 ^ 2 + z 1 ^ 2)]
    have hs2 : z 2 ^ 2 + z 3 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ z 2 ^ 2 + z 3 ^ 2); nlinarith [Real.sqrt_nonneg (z 2 ^ 2 + z 3 ^ 2)]
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 ≤ 4 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs, sq_abs]; linarith
    nlinarith [norm_nonneg z]
  have hK_tub_cpt : IsCompact K_tub := by
    refine (isCompact_closedBall (0 : Euc4) 4).of_isClosed_subset ?_ hK_tub_sub4
    have hc : Continuous fun z : Euc4 =>
        (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 + (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 := by
      have hp : ∀ i : Fin 4, Continuous (fun z : Euc4 => z i) := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      exact (((Real.continuous_sqrt.comp (((hp 0).pow 2).add ((hp 1).pow 2))).sub continuous_const).pow 2).add
        (((Real.continuous_sqrt.comp (((hp 2).pow 2).add ((hp 3).pow 2))).sub continuous_const).pow 2)
    exact isClosed_le hc continuous_const
  have hShield_cpt : IsCompact swarmW14SymShieldSet := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset ?_ (fun z hz => hz.1)
    have hp : ∀ i : Fin 4, Continuous (fun z : Euc4 => z i) := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact isClosed_closedBall.inter
      ((isClosed_le (hp 0) continuous_const).union
        ((isClosed_le (hp 2) continuous_const).union
          ((isClosed_le continuous_const (((hp 0).pow 2).add ((hp 1).pow 2))).inter
            (isClosed_le continuous_const (((hp 2).pow 2).add ((hp 3).pow 2))))))
  let K_mod : Set Euc4 := K_tub ∪ Set.range swarmModelMeridianA.framing ∪
    Set.range swarmModelMeridianB.framing ∪ swarmW14SymShieldSet
  have hK_mod_cpt : IsCompact K_mod :=
    ((hK_tub_cpt.union (isCompact_range swarmModelMeridianA.framing.continuous)).union
      (isCompact_range swarmModelMeridianB.framing.continuous)).union hShield_cpt
  have hK_mod_sub4 : K_mod ⊆ Metric.closedBall (0 : Euc4) 4 := by
    rintro z (((hz | hz) | hz) | hz)
    · exact hK_tub_sub4 hz
    · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmModelMeridianA_framing_subset_ball2 hz))
    · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmModelMeridianB_framing_subset_ball2 hz))
    · exact Metric.closedBall_subset_closedBall (by norm_num) hz.1
  have hK_mod_dom : ∀ z ∈ K_mod, ε • z ∈ close2CornerUnitDom := fun z hz =>
    ball_half_subset_close2CornerUnitDom (scaled_closedBall4_subset_ball_half hε0 (by linarith) (hK_mod_sub4 hz))
  have hf_cont : ContinuousOn (fun z : Euc4 => close2CornerEmbedUnit true (ε • z)) K_mod :=
    (contDiffOn_close2CornerEmbedUnit true).continuousOn.comp
      (continuous_const_smul ε).continuousOn hK_mod_dom
  have hImg_cpt : IsCompact ((fun z : Euc4 => close2CornerEmbedUnit true (ε • z)) '' K_mod) :=
    hK_mod_cpt.image_of_continuousOn hf_cont
  have hdisj : Disjoint parabLensBdry4D ((fun z : Euc4 => close2CornerEmbedUnit true (ε • z)) '' K_mod) := by
    rw [Set.disjoint_left]
    rintro _ hp ⟨z, hz, hEq⟩
    have hmem4D : close2CornerEmbedUnit true (ε • z) ∈ parabLens4D := by
      dsimp only at hEq
      rw [hEq]; exact ⟨hp.1, hp.2.1, hp.2.2.1,
        hp.2.2.2.elim (fun h => h.ge) (fun h => by rw [h]; nlinarith [sq_abs (close2CornerEmbedUnit true (ε • z) 1), abs_le.mp hp.2.2.1]),
        hp.2.2.2.elim (fun h => by rw [h]; nlinarith [sq_abs (close2CornerEmbedUnit true (ε • z) 1), abs_le.mp hp.2.2.1]) (fun h => h.le)⟩
    have hQ := (close2CornerEmbedUnit_mem_parabLens4D_iff true (hK_mod_dom z hz)).mp hmem4D
    have h0_ge : 0 ≤ z 0 := nonneg_of_mul_nonneg_right hQ.1 hε0
    have h1 : z 1 = 0 := (mul_eq_zero.mp hQ.2.1).resolve_left hε0.ne'
    have h2_ge : 0 ≤ z 2 := nonneg_of_mul_nonneg_right hQ.2.2.1 hε0
    have h3 : z 3 = 0 := (mul_eq_zero.mp hQ.2.2.2).resolve_left hε0.ne'
    have h02 : z 0 = 0 ∨ z 2 = 0 := by
      have hrad : 0 ≤ 1 - (ε * z 0 + ε * z 2) := by
        have := hK_mod_dom z hz; change ε * z 0 + ε * z 2 < 1 at this; linarith
      have hsq : ((1 : ℝ) * Real.sqrt (1 - (ε * z 0 + ε * z 2))) ^ 2 = 1 - (ε * z 0 + ε * z 2) := by
        rw [one_mul, Real.sq_sqrt hrad]
      rcases hp.2.2.2 with hF | hG
      · dsimp only at hEq; rw [← hEq] at hF
        change ε * z 2 - ε * z 0 = ((1 : ℝ) * Real.sqrt (1 - (ε * z 0 + ε * z 2))) ^ 2 - 1 at hF
        rw [hsq] at hF
        exact Or.inr ((mul_eq_zero.mp (by linarith : ε * z 2 = 0)).resolve_left hε0.ne')
      · dsimp only at hEq; rw [← hEq] at hG
        change ε * z 2 - ε * z 0 = 1 - ((1 : ℝ) * Real.sqrt (1 - (ε * z 0 + ε * z 2))) ^ 2 at hG
        rw [hsq] at hG
        exact Or.inl ((mul_eq_zero.mp (by linarith : ε * z 0 = 0)).resolve_left hε0.ne')
    rcases hz with ((hz | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hz
    · change (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 +
        (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 at hz
      rcases h02 with h0 | h2
      · have hsq1 : z 0 ^ 2 + z 1 ^ 2 = 0 := by rw [h0, h1]; ring
        rw [hsq1, Real.sqrt_zero] at hz
        linarith [sq_nonneg (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1)]
      · have hsq2 : z 2 ^ 2 + z 3 ^ 2 = 0 := by rw [h2, h3]; ring
        rw [hsq2, Real.sqrt_zero] at hz
        linarith [sq_nonneg (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1)]
    · linarith [(swarmModelMeridianA_framing_pos p).2, h3]
    · linarith [(swarmModelMeridianB_framing_pos p).2, h1]
    · rcases hz.2 with hz0 | hz2 | ⟨hr1, hr2⟩
      · linarith
      · linarith
      · rcases h02 with h0 | h2
        · rw [h0, h1] at hr1; norm_num at hr1
        · rw [h2, h3] at hr2; norm_num at hr2
  obtain ⟨δ_mod, hδ0, hδsub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hImg_cpt.isClosed.isOpen_compl
      (Set.disjoint_left.mp hdisj)
  refine ⟨δ_mod, hδ0, Set.disjoint_left.mpr fun y hy hmem => ?_⟩
  rcases hmem with ⟨z, hz, rfl⟩
  have hzK : z ∈ K_mod := by
    rcases hz with ((hz | hz) | hz) | hz
    · exact Or.inl (Or.inl (Or.inl (le_of_lt (show (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 +
        (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 from hz))))
    · exact Or.inl (Or.inl (Or.inr hz))
    · exact Or.inl (Or.inr hz)
    · exact Or.inr hz
  exact hδsub hy ⟨z, hzK, rfl⟩

omit [SecondCountableTopology M] in
private lemma swarmW14_tr_transport (orient : SmoothOrientation4D M) {δW : ControlRadius}
    {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col)
    {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {β : Euc 2 → M} {z y : Euc 2} (hz : ‖z‖ ≤ 1)
    (hEq : W.wCore (swarmW04GCoreParam r_e z) = β y)
    (htr : IsManifoldTransverseAt 4 W.wCore β (swarmW04GCoreParam r_e z) y) :
    manifoldTransverseSign4D orient (fun v => W.wCore (swarmW04GCoreParam r_e v)) β z y ≠ 0 := by
  obtain ⟨hd, hb⟩ := swarmW04G_bijective_fderiv_coreParam hr hr4 z
  have hint := swarmW04G_coreParam_mem_intLens hr hr4 hz
  have hlens : swarmW04LensLift (swarmW04GCoreParam r_e z) ∈ Metric.thickening W.r_W parabLens4D :=
    Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hint.1.le, hint.2.1.le, hint.2.2.le⟩
  have hfun : (fun v => W.wCore (swarmW04GCoreParam r_e v)) = W.wCore ∘ swarmW04GCoreParam r_e := rfl
  rw [hfun, manifoldTransverseSign4D_comp_diffeo_left orient
    (h := swarmW04GCoreParam r_e) (x := z)
    (swarmW04E_wCore_chart_diff W hlens) hd (det_ne_zero_of_bijective_euc2 hb)]
  refine mul_ne_zero ?_ ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mpr htr)
  split_ifs <;> norm_num

private lemma swarmW14_build_D0_GP0
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B11 : SwarmW11PreStage3Bundle A) (k : B11.F.D.κ)
    {r_e : ℝ} (hr0 : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F)}
    {b_W_K : FramedDiskBoundary M K}
    (outerCollar : OuterWhitneyCollar4D b_W b_W_K)
    (hcol_sub_N : Set.range outerCollar.collarMap ⊆ B11.F.N k)
    {b₀ : FramedDiskBoundary M K} (hb₀_map : b₀.map = b_W.map)
    (D₀ : CInfFramedDisc b₀)
    (hD₀_ext : D₀.extMap = (B11.F.W k).Ψ_W ∘ swarmW04GHandleMap r_e)
    (hD₀_core : ∀ x : ClosedD2, D₀.core x = (B11.F.W k).wCore (swarmW04GCoreParam r_e x))
    (hD₀_rng : Set.range D₀.framing ⊆ (B11.F.W k).Ψ_W '' Metric.thickening (B11.F.W k).r_W parabLens4D)
    (hD₀_bij : SwarmW04EDiscBij D₀)
    (hSubLens_core : lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8) ⊆
      swarmW04GCoreParam r_e '' Metric.ball (0 : Euc 2) (3 / 8))
    (hD₀_hits : ∀ x : ClosedD2,
      ((∃ y : ClosedD2, y ≠ x ∧ D₀.core x = D₀.core y) ∨
       D₀.core x ∈ (⋃ i, Set.range (A.F i).core) ∨
       D₀.core x ∈ (⋃ i, Set.range (A.G i).core) ∨
       (∃ l : B11.F.D.κ, l ≠ k ∧ D₀.core x ∈ (B11.F.W l).wCore '' parabLens2D)) →
      swarmW04GCoreParam r_e x ∈
        lensInnerMap (B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B11.ε_lens k ^ 2)) :
    SwarmW04EDiscGP0 A D₀ := by
  classical
  let F := B11.F
  have hBall_sub_cl : Metric.ball (0 : Euc 2) (1 - B11.ε_lens k ^ 2) ⊆
      Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8) :=
    Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by nlinarith [B11.hε_lens_pos k]))
  have hsub_open : ∀ z : ClosedD2,
      swarmW04GCoreParam r_e z ∈ lensInnerMap (B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B11.ε_lens k ^ 2) →
      (z : Euc 2) ∈ OpenD2 := fun z hz => by
    obtain ⟨u, hu, heq⟩ := hSubLens_core (Set.image_mono hBall_sub_cl hz)
    rw [← swarmW04G_injective_coreParam hr0 hr4 heq]
    exact Metric.ball_subset_ball (by norm_num) hu
  have hsub_old : ∀ z : ClosedD2,
      swarmW04GCoreParam r_e z ∈ lensInnerMap (B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B11.ε_lens k ^ 2) →
      ∃ x_old : ClosedD2, swarmW04GCoreParam (B11.col.r_e (B11.col_D_eq ▸ k)) x_old = swarmW04GCoreParam r_e z := fun z hz => by
    obtain ⟨u, hu, heq⟩ := B11.col_sub_lens_coreParam k (Set.image_mono hBall_sub_cl hz)
    exact ⟨⟨u, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hu)⟩, heq⟩
  have hdp_open : ∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D₀.core z₁ = D₀.core z₂ →
      (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2 := fun z₁ z₂ hne hEq =>
    ⟨hsub_open z₁ (hD₀_hits z₁ (Or.inl ⟨z₂, hne.symm, hEq⟩)),
     hsub_open z₂ (hD₀_hits z₂ (Or.inl ⟨z₁, hne, hEq.symm⟩))⟩
  have hdp_fin : {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ D₀.core zz.1 = D₀.core zz.2}.Finite := by
    let S_dp := {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ D₀.core zz.1 = D₀.core zz.2}
    let T_dp := {ww : ClosedD2 × ClosedD2 | ww.1 ≠ ww.2 ∧ (B11.D₀ k).core ww.1 = (B11.D₀ k).core ww.2}
    have hmap : ∀ zz ∈ S_dp, ∃ ww : ClosedD2 × ClosedD2, ww ∈ T_dp ∧
        swarmW04GCoreParam (B11.col.r_e (B11.col_D_eq ▸ k)) ww.1 = swarmW04GCoreParam r_e zz.1 ∧
        swarmW04GCoreParam (B11.col.r_e (B11.col_D_eq ▸ k)) ww.2 = swarmW04GCoreParam r_e zz.2 := fun zz hzz => by
      obtain ⟨x1, hx1⟩ := hsub_old zz.1 (hD₀_hits zz.1 (Or.inl ⟨zz.2, hzz.1.symm, hzz.2⟩))
      obtain ⟨x2, hx2⟩ := hsub_old zz.2 (hD₀_hits zz.2 (Or.inl ⟨zz.1, hzz.1, hzz.2.symm⟩))
      refine ⟨(x1, x2), ⟨fun h => hzz.1 (Subtype.ext (swarmW04G_injective_coreParam hr0 hr4
        (hx1.symm.trans ((congrArg (swarmW04GCoreParam _) (congrArg Subtype.val h)).trans hx2)))), ?_⟩, hx1, hx2⟩
      rw [B11.D₀_core_eq, B11.D₀_core_eq, hx1, hx2, ← hD₀_core, ← hD₀_core]; exact hzz.2
    let g : S_dp → T_dp := fun zz => ⟨(hmap zz.1 zz.2).choose, (hmap zz.1 zz.2).choose_spec.1⟩
    have hg_inj : Function.Injective g := fun a b hab => by
      have ha := (hmap a.1 a.2).choose_spec.2
      have hb := (hmap b.1 b.2).choose_spec.2
      have h1 : (hmap a.1 a.2).choose.1 = (hmap b.1 b.2).choose.1 := congrArg (fun p : T_dp => p.1.1) hab
      have h2 : (hmap a.1 a.2).choose.2 = (hmap b.1 b.2).choose.2 := congrArg (fun p : T_dp => p.1.2) hab
      exact Subtype.ext (Prod.ext
        (Subtype.ext (swarmW04G_injective_coreParam hr0 hr4 (ha.1.symm.trans ((congrArg (fun x : ClosedD2 => swarmW04GCoreParam _ x.1) h1).trans hb.1))))
        (Subtype.ext (swarmW04G_injective_coreParam hr0 hr4 (ha.2.symm.trans ((congrArg (fun x : ClosedD2 => swarmW04GCoreParam _ x.1) h2).trans hb.2)))))
    have : Finite T_dp := (B11.D₀_GP0 k).dp_fin.to_subtype
    have : Finite S_dp := Finite.of_injective g hg_inj
    exact Set.toFinite S_dp
  have hhitF_fin : {q : ClosedD2 × ι × ClosedD2 | D₀.core q.1 = (A.F q.2.1).core q.2.2}.Finite := by
    let S_F := {q : ClosedD2 × ι × ClosedD2 | D₀.core q.1 = (A.F q.2.1).core q.2.2}
    let T_F := {q : ClosedD2 × ι × ClosedD2 | (B11.D₀ k).core q.1 = (A.F q.2.1).core q.2.2}
    have hmap : ∀ q ∈ S_F, ∃ x_old : ClosedD2, (x_old, q.2) ∈ T_F ∧
        swarmW04GCoreParam (B11.col.r_e (B11.col_D_eq ▸ k)) x_old = swarmW04GCoreParam r_e q.1 := fun q hq => by
      obtain ⟨x_old, heq⟩ := hsub_old q.1 (hD₀_hits q.1 (Or.inr (Or.inl (mem_iUnion.mpr ⟨q.2.1, q.2.2, hq.symm⟩))))
      exact ⟨x_old, by change (B11.D₀ k).core x_old = _; rw [B11.D₀_core_eq, heq, ← hD₀_core]; exact hq, heq⟩
    let g : S_F → T_F := fun q => ⟨((hmap q.1 q.2).choose, q.1.2), (hmap q.1 q.2).choose_spec.1⟩
    have hg_inj : Function.Injective g := fun a b hab => by
      have h1 : (hmap a.1 a.2).choose = (hmap b.1 b.2).choose := congrArg (fun p : T_F => p.1.1) hab
      have h2 : a.1.2 = b.1.2 := congrArg (fun p : T_F => p.1.2) hab
      have ha := (hmap a.1 a.2).choose_spec.2
      have hb := (hmap b.1 b.2).choose_spec.2
      exact Subtype.ext (Prod.ext
        (Subtype.ext (swarmW04G_injective_coreParam hr0 hr4
          (ha.symm.trans ((congrArg (fun x : ClosedD2 => swarmW04GCoreParam _ x.1) h1).trans hb))))
        h2)
    have : Finite T_F := (B11.D₀_GP0 k).hitF_fin.to_subtype
    have : Finite S_F := Finite.of_injective g hg_inj
    exact Set.toFinite S_F
  have hhitG_fin : ∀ l : ι, {q : ClosedD2 × SphereS2 | D₀.core q.1 = (A.G l).core q.2}.Finite := fun l => by
    let S_G := {q : ClosedD2 × SphereS2 | D₀.core q.1 = (A.G l).core q.2}
    let T_G := {q : ClosedD2 × SphereS2 | (B11.D₀ k).core q.1 = (A.G l).core q.2}
    have hmap : ∀ q ∈ S_G, ∃ x_old : ClosedD2, (x_old, q.2) ∈ T_G ∧
        swarmW04GCoreParam (B11.col.r_e (B11.col_D_eq ▸ k)) x_old = swarmW04GCoreParam r_e q.1 := fun q hq => by
      obtain ⟨x_old, heq⟩ := hsub_old q.1 (hD₀_hits q.1 (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨l, q.2, hq.symm⟩)))))
      exact ⟨x_old, by change (B11.D₀ k).core x_old = _; rw [B11.D₀_core_eq, heq, ← hD₀_core]; exact hq, heq⟩
    let g : S_G → T_G := fun q => ⟨((hmap q.1 q.2).choose, q.1.2), (hmap q.1 q.2).choose_spec.1⟩
    have hg_inj : Function.Injective g := fun a b hab => by
      have h1 : (hmap a.1 a.2).choose = (hmap b.1 b.2).choose := congrArg (fun p : T_G => p.1.1) hab
      have h2 : a.1.2 = b.1.2 := congrArg (fun p : T_G => p.1.2) hab
      have ha := (hmap a.1 a.2).choose_spec.2
      have hb := (hmap b.1 b.2).choose_spec.2
      exact Subtype.ext (Prod.ext
        (Subtype.ext (swarmW04G_injective_coreParam hr0 hr4
          (ha.symm.trans ((congrArg (fun x : ClosedD2 => swarmW04GCoreParam _ x.1) h1).trans hb))))
        h2)
    have : Finite T_G := ((B11.D₀_GP0 k).hitG_fin l).to_subtype
    have : Finite S_G := Finite.of_injective g hg_inj
    exact Set.toFinite S_G
  have hloc_of_open : ∀ z : ClosedD2, (z : Euc 2) ∈ OpenD2 →
      discCoreMap4D D₀ =ᶠ[𝓝 z.1] (fun v => (F.W k).wCore (swarmW04GCoreParam r_e v)) := fun z hz => by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv
    change D₀.extMap (euc2ProdToEuc4 (v, 0)) = _
    rw [hD₀_ext]
    change (F.W k).Ψ_W (swarmW04GHandleMap r_e (euc2ProdToEuc4 (v, 0))) = _
    rw [swarmW04G_handleMap_core (mem_ball_zero_iff.mp hv).le]; rfl
  refine {
    bij := hD₀_bij
    dp_fin := hdp_fin
    dp_open := hdp_open
    bdy_avoid := fun z hmem =>
      Set.disjoint_left.mp (F.W k).disj_K
        (hD₀_rng (D₀.range_core_subset ⟨z, rfl⟩)) (Or.inr hmem)
    b_avoid_F := fun q l w hEq =>
      Set.disjoint_left.mp b_W.disjoint_obstacle ⟨q, rfl⟩
        (by rw [← hb₀_map, hEq]; exact Or.inr (mem_iUnion.mpr ⟨l, w, rfl⟩))
    b_avoid_G := fun q l u hEq => by
      have hmem_N : b₀.map q ∈ F.N k := by
        rw [hb₀_map]; exact hcol_sub_N ⟨_, outerCollar.seam_eq q⟩
      exact Set.disjoint_left.mp (F.N_avoid k) hmem_N
        (Or.inr (mem_iUnion.mpr ⟨l, u, hEq.symm⟩))
    hitF_fin := hhitF_fin
    hitF_tr := fun z l w hEq => by
      have hz_open : (z : Euc 2) ∈ OpenD2 :=
        hsub_open z (hD₀_hits z (Or.inr (Or.inl (mem_iUnion.mpr ⟨l, w, hEq.symm⟩))))
      rw [swarmW04E_sign_congr_nhds P.orient (hloc_of_open z hz_open)]
      exact swarmW14_tr_transport P.orient (F.W k) hr0 hr4 (norm_le_one_of_closedD2 z)
        (by rw [← hD₀_core z, discCoreMap4D_eq_core]; exact hEq)
        (F.whole_F_tr k l _ (swarmW04G_coreParam_mem_intLens hr0 hr4 (norm_le_one_of_closedD2 z)) w)
    hitG_fin := hhitG_fin
    hitG_tr := fun z l u hEq => by
      have hz_open : (z : Euc 2) ∈ OpenD2 :=
        hsub_open z (hD₀_hits z (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨l, u, hEq.symm⟩)))))
      rw [swarmW04E_sign_congr_nhds P.orient (hloc_of_open z hz_open)]
      exact swarmW14_tr_transport P.orient (F.W k) hr0 hr4 (norm_le_one_of_closedD2 z)
        (by rw [swarmW04E_sphereLocalCoreMap4D_coord, ← hD₀_core z, hEq])
        (F.whole_G_tr k l u _ (swarmW04G_coreParam_mem_intLens hr0 hr4 (norm_le_one_of_closedD2 z)) _
          (mem_closedBall_zero_iff.mpr (swarmW04E_sphereLocalCoord4D_norm_le u)))
    avoid_dp := fun z a b hab hEq => by
      rw [hD₀_core]
      exact F.whole_avoid_dp k _ (swarmW04G_coreParam_mem_intLens hr0 hr4 (norm_le_one_of_closedD2 z)) a b hab hEq
  }

set_option maxHeartbeats 2000000 in
/-- **Unconditional Existence of `SwarmW14PreCleanBundle η_fill P A`**. -/
theorem swarmW14_exists_preCleanBundle
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmW14PreCleanBundle η_fill P A) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  obtain ⟨B11⟩ := swarmW11_exists_preStage3Bundle A
  let F := B11.F
  -- Step 1: Choose concentric chart scale `s_c k ∈ (0, 1/16]`
  let s_c : F.D.κ → ℝ := fun k =>
    min (1 / 16 : ℝ) (min (F.ρ_c k / (128 * B11.ε_c k))
      (min (F.D.stripMargin k true / (128 * B11.ε_c k)) (F.D.stripMargin k false / (128 * B11.ε_c k))))
  have hs_c_pos : ∀ k, 0 < s_c k := fun k => by
    have hε := B11.hε_c_pos k
    exact lt_min (by norm_num) (lt_min (div_pos (F.ρ_c_pos k) (by positivity))
      (lt_min (div_pos (F.D.stripMargin_pos k true) (by positivity))
        (div_pos (F.D.stripMargin_pos k false) (by positivity))))
  have hs_c_le : ∀ k, s_c k ≤ 1 / 16 := fun k => min_le_left _ _
  let ε_c : F.D.κ → ℝ := fun k => s_c k * B11.ε_c k
  have hε_c_pos : ∀ k, 0 < ε_c k := fun k => mul_pos (hs_c_pos k) (B11.hε_c_pos k)
  have hε_c_le : ∀ k, ε_c k ≤ 1 / 64 := fun k => by nlinarith [hs_c_le k, B11.hε_c_pos k, B11.hε_c_le k]
  have hε_c_ρc : ∀ k, 64 * ε_c k < F.ρ_c k := fun k => by
    have hε := B11.hε_c_pos k
    have h1 : s_c k ≤ F.ρ_c k / (128 * B11.ε_c k) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : s_c k * (128 * B11.ε_c k) ≤ F.ρ_c k := (le_div_iff₀ (by positivity : 0 < 128 * B11.ε_c k)).mp h1
    dsimp only [ε_c]; linarith [F.ρ_c_pos k, hε_c_pos k]
  have hε_c_margin : ∀ k side, 64 * ε_c k < F.D.stripMargin k side := fun k side => by
    have hε := B11.hε_c_pos k
    cases side
    · have h1 : s_c k ≤ F.D.stripMargin k false / (128 * B11.ε_c k) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : s_c k * (128 * B11.ε_c k) ≤ F.D.stripMargin k false :=
        (le_div_iff₀ (by positivity : 0 < 128 * B11.ε_c k)).mp h1
      dsimp only [ε_c]; linarith [F.D.stripMargin_pos k false, hε_c_pos k]
    · have h1 : s_c k ≤ F.D.stripMargin k true / (128 * B11.ε_c k) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : s_c k * (128 * B11.ε_c k) ≤ F.D.stripMargin k true :=
        (le_div_iff₀ (by positivity : 0 < 128 * B11.ε_c k)).mp h1
      dsimp only [ε_c]; linarith [F.D.stripMargin_pos k true, hε_c_pos k]
  let cornerChart : ∀ k : F.D.κ, SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
      (Set.range (A.F (F.D.pair k).firstDisc).core)
      (Set.range (A.F (F.D.pair k).secondDisc).core)
      ((A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint true)) := fun k =>
    swarmW14RescaleTransverseChart (B11.cornerChart k) (mul_pos (by norm_num) (hs_c_pos k))
      (by linarith [hs_c_le k])
      (by linarith [hs_c_pos k] : 4 * ((1 / 8 : ℝ) * s_c k) < (9 / 16 : ℝ) * s_c k)
      (by linarith [hs_c_le k])
  let slipChart : ∀ k : F.D.κ, SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
      (Set.range (A.F (F.D.pair k).firstDisc).core)
      (Set.range (A.F (F.D.pair k).secondDisc).core)
      ((A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint true)) := fun k =>
    swarmW14RescaleTransverseChart (B11.cornerChart k) (mul_pos (by norm_num) (hs_c_pos k))
      (by linarith [hs_c_le k]) (by linarith [hs_c_pos k] : 4 * ((7 / 4 : ℝ) * s_c k) < 8 * s_c k)
      (by linarith [hs_c_le k])
  -- Step 2: Strip-ellipse widths `δ_s_raw` avoiding `B11.CF.x₀`, all `subLens` hits on `A.F i`, and meridian hits of `cornerChart`
  have hW_core_lf : LocallyFinite (fun l : F.D.κ => (F.W l).wCore '' parabLens2D) :=
    F.W_lf.subset fun l => by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨swarmW04LensLift p, Metric.self_subset_thickening (F.W l).hrW_pos _ ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, rfl⟩
  have hW_core_cpt : ∀ l : F.D.κ, IsCompact ((F.W l).wCore '' parabLens2D) := fun l =>
    isCompact_parabLens2D.image_of_continuousOn
      ((swarmW04_wCore_contMDiffOn (F.W l)).continuousOn.mono fun p hp =>
        Metric.self_subset_thickening (F.W l).hrW_pos _ ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩)
  have hδs_ex : ∀ k (side : Bool), ∃ d : ℝ, 0 < d ∧ d < F.D.stripMargin k side / 2 ∧
      (side = false → d < ((1 / 8 : ℝ) * ε_c k) * swarmMeridianNormalA 1) ∧
      (side = true → d < ((1 / 8 : ℝ) * ε_c k) * swarmMeridianNormalB 1) ∧
      (B11.CF.x₀ (pairArcIndex A F.D.pair (k, side))).1 ∉
        ((Homeomorph.addRight (mkEuc2 0 (F.D.stripY k side))).trans (F.D.stripMap k side)) ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + d ∧ |w 1| ≤ d} ∧
      (∀ (x : ClosedD2) (l : F.D.κ),
        (A.F (pairArcIndex A F.D.pair (k, side))).core x ∈
          (F.W l).wCore '' (lensInnerMap (B11.ε_lens l) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens l ^ 2 / 8)) →
        x.1 ∉ ((Homeomorph.addRight (mkEuc2 0 (F.D.stripY k side))).trans (F.D.stripMap k side)) ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + d ∧ |w 1| ≤ d}) := by
    intro k side
    let i := pairArcIndex A F.D.pair (k, side)
    let Ψ : Euc 2 ≃ₜ Euc 2 := (Homeomorph.addRight (mkEuc2 0 (F.D.stripY k side))).trans (F.D.stripMap k side)
    have hΨ_app : ∀ w : Euc 2, Ψ w = F.D.stripMap k side (mkEuc2 (w 0) (w 1 + F.D.stripY k side)) := fun w =>
      congrArg (F.D.stripMap k side) (by ext j; fin_cases j <;> simp [mkEuc2])
    have hseg_to_bdry : ∀ (x : ClosedD2), x.1 ∈ Ψ '' {w : Euc 2 | |w 0| ≤ 1 / 4 ∧ w 1 = 0} →
        ∃ p_b ∈ parabLensBdry4D, (A.F i).core x = F.Φ_col k p_b := by
      rintro x ⟨w, ⟨hw0, hw1⟩, hΨw⟩
      cases side
      · have hG := F.Φ_G k 0 (4 * w 0)
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [F.ρ_c_pos k])
          (by rw [abs_zero]; linarith [F.ρ_c_pos k])
        have hpar_b : parabSheetG (WithLp.toLp 2 ![0, 4 * w 0]) ∈ parabLensBdry4D := by
          refine ⟨by simp [parabSheetG], by simp [parabSheetG], ?_, Or.inr (by simp [parabSheetG])⟩
          change |4 * w 0| ≤ 1; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
        have heq_base : F.D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), 4 * w 0]) = x.1 := by
          rw [← hΨw, hΨ_app, hw1, zero_add]
          exact congrArg (F.D.stripMap k false) (by ext j; fin_cases j <;> simp [stage3ArcAffine, mkEuc2])
        refine ⟨parabSheetG (WithLp.toLp 2 ![(0 : ℝ), 4 * w 0]), hpar_b, ?_⟩
        rw [hG]
        have hz : (WithLp.toLp 2 ![(0 : ℝ), 4 * w 0, 0, 0] : Euc4) =
            euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 4 * w 0], 0) := by ext j; fin_cases j <;> rfl
        unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
        rw [hz]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [show (F.D.pair k).secondDisc = i from rfl, heq_base]
        exact ((A.F i).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      · have hF := F.Φ_F k (4 * w 0) 0 (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [F.ρ_c_pos k])
          (by rw [abs_zero]; linarith [F.ρ_c_pos k])
        have hpar_b : parabSheetF (WithLp.toLp 2 ![4 * w 0, 0]) ∈ parabLensBdry4D := by
          refine ⟨by simp [parabSheetF], by simp [parabSheetF], ?_, Or.inl (by simp [parabSheetF])⟩
          change |4 * w 0| ≤ 1; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
        have hfl : flipEuc2 (F.orient k) (WithLp.toLp 2 ![4 * w 0, (0 : ℝ)]) =
            WithLp.toLp 2 ![4 * w 0, (0 : ℝ)] := by
          cases F.orient k <;> (ext j; fin_cases j <;> simp [flipEuc2])
        have heq_base : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![4 * w 0, 0])) = x.1 := by
          rw [hfl, ← hΨw, hΨ_app, hw1, zero_add]
          exact congrArg (F.D.stripMap k true) (by ext j; fin_cases j <;> simp [stage3ArcAffine, mkEuc2])
        refine ⟨parabSheetF (WithLp.toLp 2 ![4 * w 0, (0 : ℝ)]), hpar_b, ?_⟩
        rw [hF]
        have hz : (WithLp.toLp 2 ![4 * w 0, (0 : ℝ), 0, 0] : Euc4) =
            euc2ProdToEuc4 (WithLp.toLp 2 ![4 * w 0, (0 : ℝ)], 0) := by ext j; fin_cases j <;> rfl
        unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap stage3StripBaseLift
        rw [hz]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [show (F.D.pair k).firstDisc = i from rfl, heq_base]
        exact ((A.F i).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hx₀_off : (B11.CF.x₀ i).1 ∉ Ψ '' {w : Euc 2 | |w 0| ≤ 1 / 4 ∧ w 1 = 0} := fun hmem => by
      obtain ⟨p_b, hp_b, hEq⟩ := hseg_to_bdry (B11.CF.x₀ i) hmem
      have hmem_Nk : (A.F i).core (B11.CF.x₀ i) ∈ F.N k := by
        rw [hEq]; exact interior_subset (F.Φ_sub k ⟨p_b, Metric.self_subset_thickening (F.ρ_c_pos k) _ hp_b, rfl⟩)
      exact Set.disjoint_left.mp (F.N_avoid k) hmem_Nk
        (Or.inr (mem_iUnion.mpr ⟨i, B11.CF.u₀ i, (B11.CF.diag_eq i).symm⟩))
    let S_sub : Set (Euc 2) := {u : Euc 2 | ∃ x : ClosedD2, x.1 = u ∧ ∃ l : F.D.κ,
      (A.F i).core x ∈ (F.W l).wCore '' (lensInnerMap (B11.ε_lens l) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens l ^ 2 / 8))}
    have hS_sub_fin : S_sub.Finite := by
      let L_i : Set F.D.κ := {l : F.D.κ | ((F.W l).wCore '' parabLens2D ∩ Set.range (A.F i).core).Nonempty}
      have hLi_fin : L_i.Finite := by
        choose U hU_nhds hU_fin using fun y : M => hW_core_lf y
        obtain ⟨t, ht⟩ := (isCompact_range (A.F i).core.continuous).elim_nhds_subcover U (fun y _ => hU_nhds y)
        refine (t.finite_toSet.biUnion fun y _ => hU_fin y).subset fun l ⟨m, hmW, hmF⟩ => ?_
        obtain ⟨y, hy, hmy⟩ := mem_iUnion₂.mp (ht.2 hmF)
        exact mem_iUnion₂.mpr ⟨y, hy, m, hmW, hmy⟩
      refine (hLi_fin.biUnion fun l _ =>
        ((B11.D₀_GP0 l).hitF_fin.image (fun q : ClosedD2 × ι × ClosedD2 => (q.2.2 : Euc 2)))).subset ?_
      rintro u ⟨x, rfl, l, p, hp_sub, hEq⟩
      have hp_lens : p ∈ parabLens2D := by
        obtain ⟨u', hu', rfl⟩ := hp_sub
        obtain ⟨v', hv', heq'⟩ := B11.col_sub_lens_coreParam l ⟨u', hu', rfl⟩
        rw [← heq']
        exact parabLensInt2D_subset_parabLens2D
          (swarmW04G_coreParam_mem_intLens (B11.col.hr_e_pos _) (B11.col.hr_e_le _) (by linarith [mem_ball_zero_iff.mp hv']))
      have hl_mem : l ∈ L_i := ⟨(A.F i).core x, ⟨p, hp_lens, hEq⟩, ⟨x, rfl⟩⟩
      obtain ⟨v', hv', heq'⟩ := B11.col_sub_lens_coreParam l hp_sub
      let y_l : ClosedD2 := ⟨v', Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hv')⟩
      refine mem_iUnion₂.mpr ⟨l, hl_mem, (y_l, i, x), ?_, rfl⟩
      change (B11.D₀ l).core y_l = (A.F i).core x
      rw [B11.D₀_core_eq l y_l, heq', hEq]
    have hS_sub_off : ∀ u ∈ S_sub, u ∉ Ψ '' {w : Euc 2 | |w 0| ≤ 1 / 4 ∧ w 1 = 0} := by
      rintro u ⟨x, rfl, l, hxl⟩ hmem
      obtain ⟨p_b, hp_b, hEq⟩ := hseg_to_bdry x hmem
      have hpb_col : (A.F i).core x ∈ Set.range (B11.col.outerCollar (B11.col_D_eq ▸ k)).collarMap := by
        obtain ⟨z, hz_box, hz_eq⟩ := swarmW10_parabLensBdry4D_subset_openCollarBox
          (B11.col.hr_e_pos (B11.col_D_eq ▸ k)) (B11.col.hr_e_le (B11.col_D_eq ▸ k)) hp_b
        have hdom : z ∈ close2CollarDomain := ⟨by linarith [hz_box.1], by linarith [hz_box.2.1], by linarith [hz_box.2.2]⟩
        let q_ann : outerCollarAnnulus :=
          ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz_box.2.1.le⟩,
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz_box.2.2.le⟩),
            by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖; linarith [hz_box.1]⟩
        refine ⟨q_ann, ?_⟩
        have hq_eq : handleToEuc4 q_ann.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
        rw [← B11.col.collarExt_eq (B11.col_D_eq ▸ k) q_ann, hq_eq, B11.col_collarExt_eq_W k z hdom, hz_eq]
        rw [B11.col_W_eq_topTwist k p_b (Metric.self_subset_thickening (B11.hδ_in_pos k) _ hp_b),
          topTwistDiffeo_fixes_parabLensBdry4D _ hp_b, ← hEq]
      by_cases hlk : l = k
      · subst hlk; exact Set.disjoint_left.mp (B11.col_disj_own_subLens l) hpb_col hxl
      · obtain ⟨p, hp_sub, hp_eq⟩ := hxl
        obtain ⟨v', hv', heq'⟩ := B11.col_sub_lens_coreParam l hp_sub
        have hp_lens : p ∈ parabLens2D := by
          rw [← heq']
          exact parabLensInt2D_subset_parabLens2D
            (swarmW04G_coreParam_mem_intLens (B11.col.hr_e_pos _) (B11.col.hr_e_le _) (by linarith [mem_ball_zero_iff.mp hv']))
        exact Set.disjoint_left.mp (B11.col_disj_foreign_W k l (Ne.symm hlk)) hpb_col ⟨p, hp_lens, hp_eq⟩
    let P_avoid : Set (Euc 2) := {(B11.CF.x₀ i).1} ∪ S_sub
    obtain ⟨d0, hd0_pos, hd0_lt, hd0_av⟩ := swarmW10_exists_strip_delta_avoid_finite
      Ψ (F.D.stripMargin_pos k side) ((Set.finite_singleton _).union hS_sub_fin)
      (fun p hp hmem => by
        have hp_img : p ∈ Ψ '' {w : Euc 2 | |w 0| ≤ 1 / 4 ∧ w 1 = 0} := ⟨Ψ.symm p, hmem, Ψ.apply_symm_apply p⟩
        rcases hp with hp1 | hp2
        · rw [Set.mem_singleton_iff.mp hp1] at hp_img; exact hx₀_off hp_img
        · exact hS_sub_off p hp2 hp_img)
    let bound : ℝ := if side then ε_c k * swarmMeridianNormalB 1 / 16
      else ε_c k * swarmMeridianNormalA 1 / 16
    have hbound_pos : 0 < bound := by
      cases side
      · exact div_pos (mul_pos (hε_c_pos k) swarmW14_meridianNormalA_pos.2.2.1) (by norm_num)
      · exact div_pos (mul_pos (hε_c_pos k) swarmW14_meridianNormalB_pos.2.2.1) (by norm_num)
    let d := min d0 bound
    have hshrink : ∀ p, p ∈ Ψ '' {w : Euc 2 | |w 0| ≤ 1 / 4 + d ∧ |w 1| ≤ d} →
        p ∈ Ψ '' {w : Euc 2 | |w 0| ≤ 1 / 4 + d0 ∧ |w 1| ≤ d0} := by
      rintro p ⟨w, ⟨hw0, hw1⟩, hEq⟩
      exact ⟨w, ⟨hw0.trans (by linarith [min_le_left d0 bound]),
        hw1.trans (min_le_left d0 bound)⟩, hEq⟩
    refine ⟨d, lt_min hd0_pos hbound_pos, lt_of_le_of_lt (min_le_left _ _) hd0_lt,
      fun hs => lt_of_le_of_lt (min_le_right _ _) (by
        simp only [bound, hs, Bool.false_eq_true, ↓reduceIte]
        linarith [mul_pos (hε_c_pos k) swarmW14_meridianNormalA_pos.2.2.1]),
      fun hs => lt_of_le_of_lt (min_le_right _ _) (by
        simp only [bound, hs, ↓reduceIte]
        linarith [mul_pos (hε_c_pos k) swarmW14_meridianNormalB_pos.2.2.1]),
      fun hmem => hd0_av _ (Or.inl (mem_singleton _)) (hshrink _ hmem),
      fun x l hxl hmem => hd0_av x.1 (Or.inr ⟨x, rfl, l, hxl⟩) (hshrink _ hmem)⟩
  choose δ_s_raw hδs_pos hδs_lt hδs_mA hδs_mB hδs_dual hδs_subHits using hδs_ex
  -- Step 3: Per-pair collar radius cap
  have hcap_ex : ∀ k : F.D.κ, ∃ (r_cap δ_env δ_m1 δ_m2 r_lens : ℝ),
      0 < r_cap ∧ 0 < δ_env ∧ δ_env ≤ F.ρ_cl k ∧ 0 < δ_m1 ∧ 0 < δ_m2 ∧ 0 < r_lens ∧
      r_cap < ((1 / 8 : ℝ) * ε_c k) / 16 ∧ r_cap < B11.δ_in k / 2 ∧
      (∀ side, r_cap ≤ δ_s_raw k side / 2 ∧
        r_cap ^ 2 ≤ (δ_s_raw k side) ^ 3 / (2 * (1 / 4 + δ_s_raw k side))) ∧
      Disjoint (F.Φ_col k '' Metric.thickening δ_env parabLensBdry4D)
        (B11.CF.Z_fill ∪
          (⋃ l : {l : F.D.κ // l ≠ k}, (F.W l.1).wCore '' parabLens2D) ∪
          ((F.W k).wCore '' (lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8)))) ∧
      Disjoint (Metric.thickening δ_m1 parabLensBdry4D)
        ((fun z : Euc4 => close2CornerEmbedUnit true (((1 / 8 : ℝ) * ε_c k) • z)) ''
          (DiffTop.cliffordTubularNhd 1 ∪ Set.range swarmModelMeridianA.framing ∪
            Set.range swarmModelMeridianB.framing ∪ swarmW14SymShieldSet)) ∧
      Disjoint (Metric.thickening δ_m2 parabLensBdry4D)
        ((fun z : Euc4 => close2CornerEmbedUnit true (((7 / 4 : ℝ) * ε_c k) • z)) ''
          (DiffTop.cliffordTubularNhd 1 ∪ Set.range swarmModelMeridianA.framing ∪
            Set.range swarmModelMeridianB.framing ∪ swarmW14SymShieldSet)) ∧
      Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening r_cap parabLensBdry4D)
        (Metric.thickening (min δ_env (min δ_m1 (min δ_m2 (F.ρ_cl k)))) parabLensBdry4D) ∧
      Disjoint (lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8))
        (Metric.thickening r_lens parabLensBdry2D) ∧
      r_cap ≤ r_lens / 2 := by
    intro k
    let E_for : Set M := ⋃ l : {l : F.D.κ // l ≠ k}, (F.W l.1).wCore '' parabLens2D
    have hE_for_cl : IsClosed E_for :=
      (hW_core_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l => (hW_core_cpt l.1).isClosed
    let E_ownSub : Set M :=
      (F.W k).wCore '' (lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8))
    have hE_ownSub_cl : IsClosed E_ownSub := by
      have hdom_sub : ∀ u ∈ Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8),
          u 0 ^ 2 < 1 + B11.ε_lens k ^ 2 := fun u hu => by
        have h0 : |u 0| ≤ 1 + B11.ε_lens k ^ 2 / 8 :=
          ((Real.norm_eq_abs (u 0)).symm.trans_le (PiLp.norm_apply_le u (0 : Fin 2))).trans (mem_closedBall_zero_iff.mp hu)
        have hεsq : B11.ε_lens k ^ 2 < 1 / 64 := by nlinarith [B11.hε_lens_pos k, B11.hε_lens_lt k]
        rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0), sq_pos_of_pos (B11.hε_lens_pos k)]
      have hsub_cpt : IsCompact (lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8)) :=
        (isCompact_closedBall (0 : Euc 2) _).image_of_continuousOn
          ((lensInnerMap_contDiffOn (B11.hε_lens_pos k)).continuousOn.mono hdom_sub)
      have hsub_th : lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8) ⊆
          {p : Euc 2 | swarmW04LensLift p ∈ Metric.thickening (F.W k).r_W parabLens4D} := fun p hp => by
        obtain ⟨v', hv', heq'⟩ := B11.col_sub_lens_coreParam k hp
        have hp_lens : p ∈ parabLens2D := by
          rw [← heq']
          exact parabLensInt2D_subset_parabLens2D
            (swarmW04G_coreParam_mem_intLens (B11.col.hr_e_pos _) (B11.col.hr_e_le _) (by linarith [mem_ball_zero_iff.mp hv']))
        exact Metric.self_subset_thickening (F.W k).hrW_pos _ ⟨rfl, rfl, hp_lens.1, hp_lens.2.1, hp_lens.2.2⟩
      exact (hsub_cpt.image_of_continuousOn ((swarmW04_wCore_contMDiffOn (F.W k)).continuousOn.mono hsub_th)).isClosed
    have hE_cl : IsClosed (B11.CF.Z_fill ∪ E_for ∪ E_ownSub) :=
      (B11.CF.isClosed_Z_fill.union hE_for_cl).union hE_ownSub_cl
    have hbdry_sub_img : F.Φ_col k '' parabLensBdry4D ⊆ F.D.image k := by
      rintro _ ⟨z, ⟨hz0, hz3, hz1, hzF | hzG⟩, rfl⟩
      · have hpt : z = parabSheetF (WithLp.toLp 2 ![z 1, (0 : ℝ)]) := by
          ext i; fin_cases i <;> simp [parabSheetF, hz0, hz3, hzF]
        rw [hpt, F.Φ_F k (z 1) 0 (by linarith [F.ρ_c_pos k]) (by rw [abs_zero]; positivity [F.ρ_c_pos k])]
        let s : ℝ := (1 + z 1) / 2
        have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [s]; linarith [(abs_le.mp hz1).1],
          by dsimp only [s]; linarith [(abs_le.mp hz1).2]⟩
        refine Or.inl ⟨⟨s, hs_mem⟩, ?_⟩
        have hz4 : (WithLp.toLp 2 ![z 1, (0 : ℝ), 0, 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![z 1, (0 : ℝ)], 0) := by
          ext j; fin_cases j <;> rfl
        unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap stage3StripBaseLift
        rw [hz4]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hbase : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![z 1, (0 : ℝ)])) =
            ((F.D.sideParam k true ⟨s, hs_mem⟩ : ClosedD2) : Euc 2) := by
          change F.D.stripMap k true (stage3ArcAffine (F.D.stripY k true) false (flipEuc2 (F.orient k) (WithLp.toLp 2 ![z 1, (0 : ℝ)]))) =
            F.D.stripMap k true (WithLp.toLp 2 ![-(1 / 4 : ℝ) + s / 2, F.D.stripY k true])
          congr 1; ext j; fin_cases j
          · cases F.orient k <;> (simp [stage3ArcAffine, flipEuc2, s]; ring)
          · cases F.orient k <;> simp [stage3ArcAffine, flipEuc2]
        rw [hbase]
        exact ((A.F (F.D.pair k).firstDisc).extMap_eq (F.D.sideParam k true ⟨s, hs_mem⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      · have hpt : z = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), z 1]) := by
          ext i; fin_cases i <;> simp [parabSheetG, hz0, hz3, hzG]
        rw [hpt, F.Φ_G k 0 (z 1) (by linarith [F.ρ_c_pos k]) (by rw [abs_zero]; linarith [F.ρ_c_pos k])]
        let s : ℝ := (1 + z 1) / 2
        have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [s]; linarith [(abs_le.mp hz1).1],
          by dsimp only [s]; linarith [(abs_le.mp hz1).2]⟩
        refine Or.inr ⟨⟨s, hs_mem⟩, ?_⟩
        have hz4 : (WithLp.toLp 2 ![(0 : ℝ), z 1, 0, 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), z 1], 0) := by
          ext j; fin_cases j <;> rfl
        unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
        rw [hz4]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hbase : F.D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), z 1]) =
            ((F.D.sideParam k false ⟨s, hs_mem⟩ : ClosedD2) : Euc 2) := by
          change F.D.stripMap k false (stage3ArcAffine (F.D.stripY k false) true (WithLp.toLp 2 ![(0 : ℝ), z 1])) =
            F.D.stripMap k false (WithLp.toLp 2 ![-(1 / 4 : ℝ) + s / 2, F.D.stripY k false])
          congr 1; ext j; fin_cases j
          · simp [stage3ArcAffine, s]; ring
          · simp [stage3ArcAffine]
        rw [hbase]
        exact ((A.F (F.D.pair k).secondDisc).extMap_eq (F.D.sideParam k false ⟨s, hs_mem⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hbdry_sub_obs : F.Φ_col k '' parabLensBdry4D ⊆ stage3WhitneyObstacle P A.F := by
      refine hbdry_sub_img.trans ?_
      rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨pairArcIndex A F.D.pair (k, true), F.D.sideParam k true t, rfl⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨pairArcIndex A F.D.pair (k, false), F.D.sideParam k false t, rfl⟩)
    have hpre_open : IsOpen (Metric.thickening (F.ρ_cl k) parabLensBdry4D ∩ (F.Φ_col k) ⁻¹' (B11.CF.Z_fill ∪ E_for ∪ E_ownSub)ᶜ) :=
      ((F.Φ_smooth k).mono (Metric.thickening_mono (F.ρ_cl_le k) _)).continuousOn.isOpen_inter_preimage
        Metric.isOpen_thickening hE_cl.isOpen_compl
    have hbdry_in : parabLensBdry4D ⊆ Metric.thickening (F.ρ_cl k) parabLensBdry4D ∩ (F.Φ_col k) ⁻¹' (B11.CF.Z_fill ∪ E_for ∪ E_ownSub)ᶜ := by
      intro z hz
      refine ⟨Metric.self_subset_thickening (F.ρ_cl_pos k) _ hz, fun hmem => ?_⟩
      rcases hmem with (hZ | hFor) | hOwn
      · exact Set.disjoint_left.mp B11.CF.disjoint_Z_fill_obs hZ (hbdry_sub_obs ⟨z, hz, rfl⟩)
      · obtain ⟨⟨l, hlk⟩, hW⟩ := mem_iUnion.mp hFor
        exact Set.disjoint_left.mp (B11.F_avoid_foreign l k hlk) hW (hbdry_sub_img ⟨z, hz, rfl⟩)
      · obtain ⟨z_c, hz_box, hz_eq⟩ := swarmW10_parabLensBdry4D_subset_openCollarBox
          (B11.col.hr_e_pos (B11.col_D_eq ▸ k)) (B11.col.hr_e_le (B11.col_D_eq ▸ k)) hz
        have hdom : z_c ∈ close2CollarDomain := ⟨by linarith [hz_box.1], by linarith [hz_box.2.1], by linarith [hz_box.2.2]⟩
        let q_ann : outerCollarAnnulus :=
          ⟨(⟨(euc4ToEuc2Prod z_c).1, mem_closedBall_zero_iff.mpr hz_box.2.1.le⟩,
            ⟨(euc4ToEuc2Prod z_c).2, mem_closedBall_zero_iff.mpr hz_box.2.2.le⟩),
            by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod z_c).1‖; linarith [hz_box.1]⟩
        have hmem_col : F.Φ_col k z ∈ Set.range (B11.col.outerCollar (B11.col_D_eq ▸ k)).collarMap := by
          refine ⟨q_ann, ?_⟩
          have hq_eq : handleToEuc4 q_ann.1 = z_c := euc2ProdToEuc4_euc4ToEuc2Prod z_c
          rw [← B11.col.collarExt_eq (B11.col_D_eq ▸ k) q_ann, hq_eq, B11.col_collarExt_eq_W k z_c hdom, hz_eq,
            B11.col_W_eq_topTwist k z (Metric.self_subset_thickening (B11.hδ_in_pos k) _ hz),
            topTwistDiffeo_fixes_parabLensBdry4D _ hz]
        exact Set.disjoint_left.mp (B11.col_disj_own_subLens k) hmem_col hOwn
    obtain ⟨δ0, hδ0_pos, hδ0_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hpre_open hbdry_in
    let δ_env := min δ0 (F.ρ_cl k)
    have hδ_env_pos : 0 < δ_env := lt_min hδ0_pos (F.ρ_cl_pos k)
    have hδ_env_disj : Disjoint (F.Φ_col k '' Metric.thickening δ_env parabLensBdry4D)
        (B11.CF.Z_fill ∪ E_for ∪ E_ownSub) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hmem
      exact (hδ0_sub (Metric.thickening_mono (min_le_left _ _) _ hz)).2 hmem
    obtain ⟨δ_m1, hδ_m1_pos, hδ_m1_disj⟩ :=
      swarmW14_exists_model_sep (mul_pos (by norm_num : (0 : ℝ) < 1 / 8) (hε_c_pos k))
        (by linarith [hε_c_le k, hε_c_pos k])
    have hε_slip_le : (7 / 4 : ℝ) * ε_c k ≤ 1 / 64 := by
      dsimp only [ε_c]; nlinarith [hs_c_le k, B11.hε_c_pos k, B11.hε_c_le k]
    obtain ⟨δ_m2, hδ_m2_pos, hδ_m2_disj⟩ :=
      swarmW14_exists_model_sep (mul_pos (by norm_num : (0 : ℝ) < 7 / 4) (hε_c_pos k)) hε_slip_le
    let δ_tgt := min δ_env (min δ_m1 (min δ_m2 (F.ρ_cl k)))
    have hδ_tgt_pos : 0 < δ_tgt := lt_min hδ_env_pos (lt_min hδ_m1_pos (lt_min hδ_m2_pos (F.ρ_cl_pos k)))
    have htw_open : IsOpen (Metric.thickening (1 / 8 : ℝ) parabLensBdry4D ∩
        (topTwistDiffeo (F.W k).m) ⁻¹' Metric.thickening δ_tgt parabLensBdry4D) :=
      (topTwistDiffeo_contDiffOn (F.W k).m (by norm_num : (1 / 8 : ℝ) < 1 / 4)).continuousOn.isOpen_inter_preimage
        Metric.isOpen_thickening Metric.isOpen_thickening
    have htw_in : parabLensBdry4D ⊆ Metric.thickening (1 / 8 : ℝ) parabLensBdry4D ∩
        (topTwistDiffeo (F.W k).m) ⁻¹' Metric.thickening δ_tgt parabLensBdry4D := fun z hz => by
      refine ⟨Metric.self_subset_thickening (by norm_num) _ hz, ?_⟩
      change topTwistDiffeo (F.W k).m z ∈ Metric.thickening δ_tgt parabLensBdry4D
      rw [topTwistDiffeo_fixes_parabLensBdry4D _ hz]
      exact Metric.self_subset_thickening hδ_tgt_pos _ hz
    obtain ⟨ρ_tw, hρ_tw_pos, hρ_tw_sub⟩ :=
      isCompact_parabLensBdry4D.exists_thickening_subset_open htw_open htw_in
    obtain ⟨r_lens, hr_lens_pos, hr_lens_disj, _⟩ :=
      swarmW11_exists_lensInnerMap_margin (B11.hε_lens_pos k) (B11.hε_lens_lt k)
    let b_s (side : Bool) : ℝ := min (δ_s_raw k side / 2)
      (Real.sqrt ((δ_s_raw k side) ^ 3 / (2 * (1 / 4 + δ_s_raw k side))))
    have hb_s_pos : ∀ side, 0 < b_s side := fun side => by
      have hd := hδs_pos k side; exact lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
    let r_cap := min (ε_c k / 256) (min (B11.δ_in k / 4) (min ρ_tw (min (r_lens / 2) (min (b_s true) (b_s false)))))
    have hr_cap_pos : 0 < r_cap := lt_min (by linarith [hε_c_pos k])
      (lt_min (by linarith [B11.hδ_in_pos k]) (lt_min hρ_tw_pos (lt_min (by positivity)
        (lt_min (hb_s_pos true) (hb_s_pos false)))))
    have hrc_bs : ∀ side, r_cap ≤ b_s side := fun side => by
      cases side
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
    refine ⟨r_cap, δ_env, δ_m1, δ_m2, r_lens, hr_cap_pos, hδ_env_pos, min_le_right _ _,
      hδ_m1_pos, hδ_m2_pos, hr_lens_pos,
      lt_of_le_of_lt (min_le_left _ _) (by linarith [hε_c_pos k]),
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith [B11.hδ_in_pos k]),
      fun side => ⟨(hrc_bs side).trans (min_le_left _ _), ?_⟩,
      hδ_env_disj, hδ_m1_disj, hδ_m2_disj,
      fun z hz => (hρ_tw_sub (Metric.thickening_mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) _ hz)).2,
      hr_lens_disj,
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
    have hsq1 : r_cap ≤ Real.sqrt ((δ_s_raw k side) ^ 3 / (2 * (1 / 4 + δ_s_raw k side))) :=
      (hrc_bs side).trans (min_le_right _ _)
    have hnn : 0 ≤ (δ_s_raw k side) ^ 3 / (2 * (1 / 4 + δ_s_raw k side)) := by
      have hd := hδs_pos k side; positivity
    calc r_cap ^ 2 ≤ (Real.sqrt ((δ_s_raw k side) ^ 3 / (2 * (1 / 4 + δ_s_raw k side)))) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg ((δ_s_raw k side) ^ 3 / (2 * (1 / 4 + δ_s_raw k side)))]) hsq1
      _ = (δ_s_raw k side) ^ 3 / (2 * (1 / 4 + δ_s_raw k side)) := Real.sq_sqrt hnn
  choose r_cap δ_env δ_m1 δ_m2 r_lens hr_cap_pos hδ_env_pos hδ_env_le hδ_m1_pos hδ_m2_pos hr_lens_pos
    hrc_cor hrc_δin hrc_δs hδ_env_disj hδ_m1_disj hδ_m2_disj htw_maps hr_lens_disj hrc_rlens using hcap_ex
  -- Step 4: Build shrunk collar `col`, reframed family `R`, and excision
  obtain ⟨r_e, collarExt, b_W, b_W_K, outerCollar, hr0, hr4, hrρ, hrm, hdef, hsm, hbij, hinj, hsubN,
      hobs, heq, hpair, hr_cap_le, hr_top_le, hce_eq_W, ⟨R⟩⟩ :=
    swarmW04H_thinF_exists_collarData_of_wholeFamily F r_cap hr_cap_pos
  let col := SwarmW04HCollarData.ofWholeFamily F r_e collarExt b_W b_W_K outerCollar
    hr0 hr4 hrρ hrm hdef hsm hbij hinj hsubN hobs heq hpair
  have hcol_sub_env : ∀ k, Set.range (outerCollar k).collarMap ⊆
      F.Φ_col k '' Metric.thickening (δ_env k) parabLensBdry4D := fun k => by
    rintro _ ⟨p, rfl⟩
    rw [← heq k p, hdef k _]
    have hth : close2CollarEmbed (r_e k) (handleToEuc4 p.1) ∈ Metric.thickening (r_cap k) parabLensBdry4D :=
      Metric.thickening_mono (hr_cap_le k) _
        (close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) (outerCollarAnnulus_mem_close2CollarDomain p))
    exact ⟨_, Metric.thickening_mono (min_le_left _ _) _ (htw_maps k hth), rfl⟩
  have hcol_disj_Z : ∀ k, Disjoint (Set.range (outerCollar k).collarMap) B11.CF.Z_fill := fun k =>
    ((hδ_env_disj k).mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left (hcol_sub_env k)
  have hcol_disj_forW : ∀ k l, k ≠ l →
      Disjoint (Set.range (outerCollar k).collarMap) ((F.W l).wCore '' parabLens2D) := fun k l hkl =>
    ((hδ_env_disj k).mono_right
      (((Set.subset_iUnion (fun q : {q : F.D.κ // q ≠ k} => (F.W q.1).wCore '' parabLens2D) ⟨l, hkl.symm⟩).trans
        Set.subset_union_right).trans Set.subset_union_left)).mono_left (hcol_sub_env k)
  have hcol_disj_ownSub : ∀ k, Disjoint (Set.range (outerCollar k).collarMap)
      ((F.W k).wCore '' (lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8))) := fun k =>
    ((hδ_env_disj k).mono_right Set.subset_union_right).mono_left (hcol_sub_env k)
  have hcol_sub_N : ∀ k, Set.range (outerCollar k).collarMap ⊆ F.N k := fun k => by
    rintro _ ⟨p, rfl⟩; rw [← heq k p]
    exact interior_subset (hsubN k ⟨handleToEuc4 p.1, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
  have hmod_disj_col : ∀ (k l : F.D.κ) (s_m : ℝ) (hs_m : 0 < s_m) (hs_m_le : s_m ≤ 1 / 2)
      (h16ρ : 16 * (s_m * B11.ε_c k) ≤ F.ρ_c k)
      (δ_m : ℝ) (hδm_sub : ∀ z ∈ Metric.thickening (r_cap k) parabLensBdry4D,
        topTwistDiffeo (F.W k).m z ∈ Metric.thickening δ_m parabLensBdry4D ∩ Metric.thickening (F.ρ_cl k) parabLensBdry4D)
      (hδm_disj : Disjoint (Metric.thickening δ_m parabLensBdry4D)
        ((fun z : Euc4 => close2CornerEmbedUnit true ((s_m * B11.ε_c k) • z)) ''
          (DiffTop.cliffordTubularNhd 1 ∪ Set.range swarmModelMeridianA.framing ∪
            Set.range swarmModelMeridianB.framing ∪ swarmW14SymShieldSet))),
      Disjoint ((fun z => (B11.cornerChart k).chart.scaledEmbed (s_m • z)) ''
        (DiffTop.cliffordTubularNhd 1 ∪ Set.range swarmModelMeridianA.framing ∪
          Set.range swarmModelMeridianB.framing ∪ swarmW14SymShieldSet))
        (Set.range (outerCollar l).collarMap) := by
    intro k l s_m hs_m hs_m_le h16ρ δ_m hδm_sub hδm_disj
    by_cases hkl : k = l
    · subst hkl
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨p, hp⟩
      rw [← heq k p, hdef k _] at hp
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
        rcases hz with ((hz | hz) | hz) | hz
        · exact Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hz)
        · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmModelMeridianA_framing_subset_ball2 hz))
        · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmModelMeridianB_framing_subset_ball2 hz))
        · exact Metric.closedBall_subset_closedBall (by norm_num) hz.1
      have hsz4 : s_m • z ∈ Metric.closedBall (0 : Euc4) 4 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs_m]
        nlinarith [mem_closedBall_zero_iff.mp hz4, norm_nonneg z]
      dsimp only at hp
      rw [B11.corner_scaledEmbed_eq k (s_m • z) hsz4, smul_smul, mul_comm (B11.ε_c k) s_m] at hp
      have hbd := close2CornerEmbedUnit_scaled_bounds true (mul_pos hs_m (B11.hε_c_pos k))
        (by nlinarith [B11.hε_c_pos k, B11.hε_c_le k]) (Metric.closedBall_subset_closedBall (by norm_num) hz4)
      have hth_c : close2CornerEmbedUnit true ((s_m * B11.ε_c k) • z) ∈ Metric.thickening (F.ρ_c k) parabLensBdry4D :=
        Metric.thickening_mono h16ρ _ hbd.2.1
      have hth_p := hδm_sub _ (Metric.thickening_mono (hr_cap_le k) _
        (close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) (outerCollarAnnulus_mem_close2CollarDomain p)))
      have hinj_eq := F.Φ_inj k (Metric.thickening_mono (F.ρ_cl_le k) _ hth_p.2) hth_c hp
      exact Set.disjoint_left.mp hδm_disj hth_p.1 ⟨z, hz, hinj_eq.symm⟩
    · refine (F.N_pw hkl).mono ?_ (hcol_sub_N l)
      rintro _ ⟨z, hz, rfl⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
        rcases hz with ((hz | hz) | hz) | hz
        · exact Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hz)
        · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmModelMeridianA_framing_subset_ball2 hz))
        · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmModelMeridianB_framing_subset_ball2 hz))
        · exact Metric.closedBall_subset_closedBall (by norm_num) hz.1
      have hsz4 : s_m • z ∈ Metric.closedBall (0 : Euc4) 4 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs_m]
        nlinarith [mem_closedBall_zero_iff.mp hz4, norm_nonneg z]
      exact interior_subset (B11.corner_imgBall_sub_N k
        ((B11.cornerChart k).chart.scaledEmbed_subset_imgBall (B11.cornerChart k).scale_four.le ⟨s_m • z, hsz4, rfl⟩))
  -- Step 5: Relative collar excision via `close2_relativeCollarExcision`
  let U_exc : F.D.κ → Set M := fun k => collarExt k '' boostAnnulusOpen (1 / 8)
  have hOpen_homeo : ∀ k : F.D.κ, ∃ (hU : IsOpen (U_exc k)) (e : boostAnnulusOpen (1 / 8) ≃ₜ U_exc k),
      ∀ x : boostAnnulusOpen (1 / 8), (e x).1 = collarExt k x.1 := fun k => by
    have hsub_dom := boostAnnulusOpen_eighth_subset_close2CollarDomain
    obtain ⟨ec, _, hec_src, hec_tgt, hec_symm, hec_apply⟩ :=
      openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain (hsm k) (hinj k) (hbij k)
    have hU_eq : U_exc k = ec.symm '' boostAnnulusOpen (1 / 8) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hec_symm x (hsub_dom hx)⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hec_symm x (hsub_dom hx)).symm⟩
    have hU_open : IsOpen (U_exc k) := by
      rw [hU_eq]
      exact (ec.symm.isOpen_image_iff_of_subset_source (by simpa [hec_tgt] using hsub_dom)).mpr
        (isOpen_boostAnnulusOpen (1 / 8))
    have hU_sub_src : U_exc k ⊆ ec.source := by rw [hec_src]; exact Set.image_mono hsub_dom
    refine ⟨hU_open, {
      toFun := fun x => ⟨collarExt k x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨ec y.1, by rcases y.2 with ⟨x, hx, hEq⟩; rw [← hEq, hec_apply x (hsub_dom hx)]; exact hx⟩
      left_inv := fun x => Subtype.ext (hec_apply x.1 (hsub_dom x.2))
      right_inv := fun y => Subtype.ext (by
        rcases y.2 with ⟨x, hx, hEq⟩; change collarExt k (ec y.1) = y.1; rw [← hEq, hec_apply x (hsub_dom hx)])
      continuous_toFun := continuous_induced_rng.mpr
        ((hsm k).continuousOn.comp_continuous continuous_subtype_val fun x => hsub_dom x.2)
      continuous_invFun := continuous_induced_rng.mpr
        (ec.continuousOn.comp_continuous continuous_subtype_val fun y => hU_sub_src y.2)
    }, fun _ => rfl⟩
  choose hU_exc_open Φ_exc hΦ_exc_val using hOpen_homeo
  have hU_sub_N : ∀ k, U_exc k ⊆ F.N k := fun k =>
    (Set.image_mono boostAnnulusOpen_eighth_subset_close2CollarDomain).trans ((hsubN k).trans interior_subset)
  let excision : P1ARelativeCollarExcision
      (fun k => (col.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
      (stage3WhitneyObstacle P A.F) :=
    close2_relativeCollarExcision U_exc hU_exc_open (F.N_lf.subset hU_sub_N)
      (fun k l hkl => (F.N_pw hkl).mono (hU_sub_N k) (hU_sub_N l))
      (fun k => (hasControlDiameter_mono_radius
        (p1aPreparedDiscWhitneyLoopRadius_le_excision η_fill) (F.N_small k)).mono (hU_sub_N k))
      r_e hr0 hr4 Φ_exc
      (fun k x => by
        rw [hΦ_exc_val k x]
        constructor
        · rintro ⟨p, hp, hEq⟩
          change (outerCollar k).collarMap p = collarExt k x.1 at hEq
          rw [← heq k p] at hEq
          have hx_eq := hinj k (outerCollarAnnulus_mem_close2CollarDomain p)
            (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2) hEq
          rw [← hx_eq]; refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
          · exact hp
          · exact norm_le_one_of_closedD2 p.1.1
          · exact norm_le_one_of_closedD2 p.1.2
        · intro hbox
          let p : outerCollarAnnulus :=
            ⟨(⟨(euc4ToEuc2Prod x.1).1, mem_closedBall_zero_iff.mpr hbox.2.1⟩,
              ⟨(euc4ToEuc2Prod x.1).2, mem_closedBall_zero_iff.mpr hbox.2.2⟩),
              by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod x.1).1‖; linarith only [hbox.1]⟩
          refine ⟨p, hbox.1, ?_⟩
          change (outerCollar k).collarMap p = collarExt k x.1
          rw [← heq k p, show handleToEuc4 p.1 = x.1 from euc2ProdToEuc4_euc4ToEuc2Prod x.1])
      (fun k => by
        rintro _ ⟨p, hp, rfl⟩
        change (outerCollar k).collarMap p ∈ U_exc k
        rw [← heq k p]
        refine ⟨handleToEuc4 p.1, ⟨?_, ?_, ?_⟩, rfl⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
        · have hp' : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := hp; linarith only [hp']
        · linarith only [norm_le_one_of_closedD2 p.1.1]
        · linarith only [norm_le_one_of_closedD2 p.1.2])
      (fun k x => by rw [hΦ_exc_val k x]; exact hobs k x.1 (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2))
  -- Step 6: Raw inner Whitney discs `D₀ k` on `col`
  let b₀ : F.D.κ → FramedDiskBoundary M K := fun k =>
    ⟨(b_W k).map, (b_W k).isEmbedding,
      (b_W k).disjoint_obstacle.mono_right (Set.subset_union_left.trans Set.subset_union_left)⟩
  let extD₀ : F.D.κ → Euc4 → M := fun k => (F.W k).Ψ_W ∘ swarmW04GHandleMap (r_e k)
  have hmem_W : ∀ k z, swarmW04GHandleMap (r_e k) z ∈ Metric.thickening (F.W k).r_W parabLens4D := fun k z =>
    Metric.thickening_mono ((hr_top_le k).trans (F.W k).hrtop_le) _ (swarmW04G_handleMap_mem_thickening (hr0 k) (hr4 k) z)
  have hext_sm : ∀ k, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (extD₀ k) := fun k z =>
    ((F.W k).contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W k z))).comp z
      (swarmW04G_contDiff_handleMap (hr0 k) (hr4 k)).contMDiff.contMDiffAt
  have hext_bij : ∀ k, ∀ z ∈ swarmW04GHandleOmega,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extD₀ k z) ∘ extD₀ k) z) := fun k z hz => by
    obtain ⟨hd, hb⟩ := swarmW04G_handleMap_bij (hr0 k) (hr4 k) hz
    exact swarmW04D_bij_comp
      ((F.W k).contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W k z)))
      ((F.W k).bij_fderiv_Ψ _ (hmem_W k z)) hd hb
  have hBand_to_colDom : ∀ (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2)) ∈ close2CollarDomain := fun p hp => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hp]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [norm_le_one_of_closedD2 p.1]
    · linarith only [norm_le_one_of_closedD2 p.2]
  have hBand_eq_collarExt : ∀ k (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      extD₀ k (handleToEuc4 p) = collarExt k (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))) := fun k p hp => by
    change (F.W k).Ψ_W (swarmW04GHandleMap (r_e k) (handleToEuc4 p)) = _
    rw [swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p)]
    rw [hce_eq_W k _ (hBand_to_colDom p hp)]; rfl
  let D₀ : ∀ k, CInfFramedDisc (b₀ k) := fun k => {
    framing := ⟨fun p => extD₀ k (handleToEuc4 p),
      (hext_sm k).continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      have hp1 : (7 / 16 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
      exact (hBand_eq_collarExt k p.1 hp1).trans (by
        have hseam := (outerCollar k).seam_eq p
        rw [← heq k _] at hseam
        exact hseam)
    disjoint_K := (((F.W k).disj_K.mono_right Set.subset_union_left).mono_left
      (by rintro _ ⟨p, rfl⟩; exact ⟨_, hmem_W k _, rfl⟩))
    locally_injective := fun p => by
      obtain ⟨V, hVo, hpV, -, hVinj, -⟩ := exists_open_injOn_of_contMDiffOn_bijective_fderiv
        swarmW04G_isOpen_handleOmega (hext_sm k).contMDiffOn (hext_bij k)
        swarmW04G_isOpen_handleOmega subset_rfl (swarmW04G_handleToEuc4_mem_omega p)
      exact ⟨handleToEuc4 ⁻¹' V,
        isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV),
        fun q₁ h₁ q₂ h₂ h => isEmbedding_handleToEuc4.injective (hVinj h₁ h₂ h)⟩
    extMap := extD₀ k
    contMDiff_extMap := hext_sm k
    extMap_eq := fun _ => rfl
  }
  have hD₀_core : ∀ k (x : ClosedD2), (D₀ k).core x = (F.W k).wCore (swarmW04GCoreParam (r_e k) x) := fun k x => by
    change (F.W k).Ψ_W (swarmW04GHandleMap (r_e k) (euc2ProdToEuc4 ((x : Euc 2), 0))) = _
    rw [swarmW04G_handleMap_core (norm_le_one_of_closedD2 x)]; rfl
  have hD₀_rng : ∀ k, Set.range (D₀ k).framing ⊆ (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D := fun k => by
    rintro _ ⟨p, rfl⟩; exact ⟨_, hmem_W k (handleToEuc4 p), rfl⟩
  have hSubLens_core : ∀ k,
      lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8) ⊆
        swarmW04GCoreParam (r_e k) '' Metric.ball (0 : Euc 2) (3 / 8) := fun k => by
    have hεsq : B11.ε_lens k ^ 2 < 1 / 64 := by nlinarith [B11.hε_lens_pos k, B11.hε_lens_lt k]
    have hdom : ∀ u ∈ Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8), u 0 ^ 2 < 1 + B11.ε_lens k ^ 2 := fun u hu => by
      have h0 : |u 0| ≤ 1 + B11.ε_lens k ^ 2 / 8 :=
        ((Real.norm_eq_abs (u 0)).symm.trans_le (PiLp.norm_apply_le u (0 : Fin 2))).trans (mem_closedBall_zero_iff.mp hu)
      rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0), sq_pos_of_pos (B11.hε_lens_pos k)]
    have hconn : IsConnected (lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8)) :=
      ((convex_closedBall (0 : Euc 2) _).isConnected (Metric.nonempty_closedBall.mpr (by positivity))).image _
        ((lensInnerMap_contDiffOn (B11.hε_lens_pos k)).continuousOn.mono hdom)
    have h0_mem : (0 : Euc 2) ∈ lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8) :=
      ⟨0, Metric.mem_closedBall_self (by positivity), swarmW11_lensInnerMap_zero _⟩
    exact swarmW11_connected_subset_coreParam_ball (hr0 k) (hr4 k) hconn h0_mem
      ((hr_lens_disj k).mono_right (Metric.thickening_mono (by linarith [hr_cap_le k, hrc_rlens k, hr0 k]) _))
  -- Helper: classify any `p ∈ parabLensInt2D` into either `B11.D₀ k` or `B11.col.outerCollar k`!
  have hB11_classify : ∀ (k : F.D.κ) (p : Euc 2), p ∈ parabLensInt2D →
      (∃ x_old : ClosedD2, swarmW04GCoreParam (B11.col.r_e (B11.col_D_eq ▸ k)) x_old = p ∧
        (B11.D₀ k).core x_old = (F.W k).wCore p) ∨
      ((F.W k).wCore p ∈ Set.range (B11.col.outerCollar (B11.col_D_eq ▸ k)).collarMap ∧
        swarmW04LensLift p ∈ Metric.thickening (B11.δ_in k) parabLensBdry4D ∧
        (F.W k).wCore p ∉ stage3WhitneyObstacle P A.F) := by
    intro k p hp_int
    let r_old := B11.col.r_e (B11.col_D_eq ▸ k)
    have hr_old0 : 0 < r_old := B11.col.hr_e_pos _
    have hr_old4 : r_old ≤ 1 / 4 := B11.col.hr_e_le _
    obtain ⟨u, hu1, huEq⟩ := swarmW14_parabLens2D_subset_psi2_radU_ball hr_old0 hr_old4
      (parabLensInt2D_subset_parabLens2D hp_int)
    by_cases hu_half : ‖u‖ ≤ 1 / 2
    · left
      let x_old : ClosedD2 := ⟨(2 : ℝ) • u, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith⟩
      have hcp : swarmW04GCoreParam r_old x_old = p := by
        unfold swarmW04GCoreParam; dsimp only [x_old]; rw [smul_smul]; norm_num; exact huEq
      exact ⟨x_old, hcp, (B11.D₀_core_eq k x_old).trans (congrArg (F.W k).wCore hcp)⟩
    · right
      push Not at hu_half
      have hdom : euc2ProdToEuc4 (u, (0 : Euc 2)) ∈ close2CollarDomain := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        · linarith
        · linarith [mem_ball_zero_iff.mp hu1]
        · simp
      have hce_lift : close2CollarEmbed r_old (euc2ProdToEuc4 (u, (0 : Euc 2))) = swarmW04LensLift p := by
        have hv0 : close2RadV close2EtaH (0 : Euc 2) = 0 := by simp [close2RadV]
        have hstr : close2ToStraightW (euc2ProdToEuc4 (u, (0 : Euc 2))) =
            mkEuc4 0 (close2RadU u 0) (close2RadU u 1) 0 := by
          unfold close2ToStraightW; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hv0]
          simpa using close2Straighten_eq_self_of_x0_zero (η := close2EtaH) close2EtaH_pos
            (by linarith [close2EtaH_le_const]) (y := mkEuc4 0 (close2RadU u 0) (close2RadU u 1) 0) rfl
        have hw2 : (WithLp.toLp 2 ![close2ToStraightW (euc2ProdToEuc4 (u, (0 : Euc 2))) 1,
            close2ToStraightW (euc2ProdToEuc4 (u, (0 : Euc 2))) 2] : Euc 2) = close2RadU u := by
          rw [hstr]; ext j; fin_cases j <;> rfl
        have huEq' : close2Psi2 r_old (close2RadU u) = p := huEq
        unfold close2CollarEmbed; dsimp only; rw [hw2, huEq', hstr]
        ext i; fin_cases i <;> simp [mkEuc4, swarmW04LensLift]
      let q_ann : outerCollarAnnulus :=
        ⟨(⟨u, Metric.ball_subset_closedBall hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          by change (1 / 4 : ℝ) ≤ ‖u‖; linarith⟩
      have hq_euc : handleToEuc4 q_ann.1 = euc2ProdToEuc4 (u, (0 : Euc 2)) := rfl
      have hw_eq : (F.W k).wCore p = (B11.col.outerCollar (B11.col_D_eq ▸ k)).collarMap q_ann := by
        rw [← B11.col.collarExt_eq (B11.col_D_eq ▸ k) q_ann, hq_euc, B11.col_collarExt_eq_W k _ hdom]
        change (F.W k).Ψ_W (swarmW04LensLift p) = (F.W k).Ψ_W (close2CollarEmbed r_old (euc2ProdToEuc4 (u, 0)))
        rw [hce_lift]
      have hth_δ : swarmW04LensLift p ∈ Metric.thickening (B11.δ_in k) parabLensBdry4D := by
        rw [← hce_lift]
        exact Metric.thickening_mono (by linarith [B11.col_r_e_lt_δin k, hr_old0]) _
          (close2CollarEmbed_mem_thickening hr_old0 hr_old4 hdom)
      have hno_obs : (F.W k).wCore p ∉ stage3WhitneyObstacle P A.F := by
        rw [hw_eq, ← B11.col.collarExt_eq (B11.col_D_eq ▸ k) q_ann, hq_euc]
        intro hmem
        have hsh := (B11.col.collarExt_obstacle_iff (B11.col_D_eq ▸ k) _ hdom).mp hmem
        change close2CollarEmbed r_old (euc2ProdToEuc4 (u, 0)) ∈ _ at hsh
        rw [hce_lift] at hsh
        rcases hsh with ⟨q, hq⟩ | ⟨q, hq⟩
        · have h1 := congrArg (fun z : Euc4 => z 1) hq
          have h2 := congrArg (fun z : Euc4 => z 2) hq
          change q 0 = p 0 at h1; change q 0 ^ 2 - 1 = p 1 at h2
          rw [h1] at h2; linarith [hp_int.2.1, h2]
        · have h1 := congrArg (fun z : Euc4 => z 1) hq
          have h2 := congrArg (fun z : Euc4 => z 2) hq
          change q 1 = p 0 at h1; change 1 - q 1 ^ 2 = p 1 at h2
          rw [h1] at h2; linarith [hp_int.2.2, h2]
      exact ⟨⟨q_ann, hw_eq.symm⟩, hth_δ, hno_obs⟩
  -- Prove `D₀_hits_in_subLens` cleanly using `hB11_classify`!
  have hD₀_hits : ∀ k (x : ClosedD2),
      ((∃ y : ClosedD2, y ≠ x ∧ (D₀ k).core x = (D₀ k).core y) ∨
       (D₀ k).core x ∈ (⋃ i, Set.range (A.F i).core) ∨
       (D₀ k).core x ∈ (⋃ i, Set.range (A.G i).core) ∨
       (∃ l : F.D.κ, l ≠ k ∧ (D₀ k).core x ∈ (F.W l).wCore '' parabLens2D)) →
      swarmW04GCoreParam (r_e k) x ∈
        lensInnerMap (B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B11.ε_lens k ^ 2) := by
    intro k x hhit
    set px : Euc 2 := swarmW04GCoreParam (r_e k) x
    have hpx_int : px ∈ parabLensInt2D := swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 x)
    have houter_bad : ∀ p ∈ parabLensInt2D,
        ((F.W k).wCore p ∈ Set.range (B11.col.outerCollar (B11.col_D_eq ▸ k)).collarMap ∧
          swarmW04LensLift p ∈ Metric.thickening (B11.δ_in k) parabLensBdry4D ∧
          (F.W k).wCore p ∉ stage3WhitneyObstacle P A.F) →
        ¬ ((F.W k).wCore p ∈ (⋃ i, Set.range (A.F i).core) ∨
           (F.W k).wCore p ∈ (⋃ i, Set.range (A.G i).core) ∨
           (∃ l : F.D.κ, l ≠ k ∧ (F.W k).wCore p ∈ (F.W l).wCore '' parabLens2D)) := by
      intro p _ ⟨hcol_mem, _, hno_obs⟩ hbad
      rcases hbad with hF | hG | ⟨l, hlk, hWl⟩
      · exact hno_obs (Or.inr hF)
      · have hNk : (F.W k).wCore p ∈ F.N k := by
          obtain ⟨q, hq⟩ := hcol_mem
          rw [← hq, ← B11.col.collarExt_eq (B11.col_D_eq ▸ k) q]
          have hsub := B11.col.collarExt_sub_N (B11.col_D_eq ▸ k)
            ⟨handleToEuc4 q.1, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩
          rw [B11.col_N_eq k] at hsub; exact interior_subset hsub
        exact Set.disjoint_left.mp (F.N_avoid k) hNk (Or.inr hG)
      · exact Set.disjoint_left.mp (B11.col_disj_foreign_W k l (Ne.symm hlk)) hcol_mem hWl
    have hself_outer : ∀ (p₁ p₂ : Euc 2), p₁ ∈ parabLensInt2D → p₂ ∈ parabLensInt2D → p₁ ≠ p₂ →
        (F.W k).wCore p₁ = (F.W k).wCore p₂ →
        ((F.W k).wCore p₁ ∈ Set.range (B11.col.outerCollar (B11.col_D_eq ▸ k)).collarMap ∧
          swarmW04LensLift p₁ ∈ Metric.thickening (B11.δ_in k) parabLensBdry4D ∧
          (F.W k).wCore p₁ ∉ stage3WhitneyObstacle P A.F) → False := by
      intro p₁ p₂ _ hp₂_int hne hEq ⟨hcol1, hth1, _⟩
      have hp₂_not_sub : p₂ ∉ lensInnerMap (B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B11.ε_lens k ^ 2 / 8) := by
        intro hmem
        exact Set.disjoint_left.mp (B11.col_disj_own_subLens k) hcol1 ⟨p₂, hmem, hEq.symm⟩
      have hp₂_not_b : p₂ ∉ lensInnerMap (B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B11.ε_lens k ^ 2) :=
        fun h => hp₂_not_sub (Set.image_mono (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by nlinarith [B11.hε_lens_pos k]))) h)
      obtain ⟨q_b, hq_b, hdist_b⟩ :=
        lensInnerMap_compl_close_bdry (B11.hε_lens_pos k) (B11.hε_lens_lt k)
          (parabLensInt2D_subset_parabLens2D hp₂_int) hp₂_not_b
      have hth2 : swarmW04LensLift p₂ ∈ Metric.thickening (B11.δ_in k) parabLensBdry4D := by
        refine Metric.mem_thickening_iff.mpr ⟨swarmW04LensLift q_b, ⟨rfl, rfl, hq_b.1, hq_b.2⟩, ?_⟩
        have hdeq : dist (swarmW04LensLift p₂) (swarmW04LensLift q_b) = dist p₂ q_b := by
          rw [dist_eq_norm, dist_eq_norm]
          have hsq : ‖swarmW04LensLift p₂ - swarmW04LensLift q_b‖ ^ 2 = ‖p₂ - q_b‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [swarmW04LensLift, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (swarmW04LensLift p₂ - swarmW04LensLift q_b), norm_nonneg (p₂ - q_b)]
        rw [hdeq]; exact lt_of_le_of_lt hdist_b (B11.hε_lens_15 k)
      have htw_eq : F.Φ_col k (topTwistDiffeo (F.W k).m (swarmW04LensLift p₁)) =
          F.Φ_col k (topTwistDiffeo (F.W k).m (swarmW04LensLift p₂)) := by
        rw [← B11.col_W_eq_topTwist k _ hth1, ← B11.col_W_eq_topTwist k _ hth2]; exact hEq
      have hl_eq := B11.col_tw_inj k hth1 hth2 htw_eq
      exact hne (by ext j; fin_cases j <;> [exact congrArg (fun z : Euc4 => z 1) hl_eq; exact congrArg (fun z : Euc4 => z 2) hl_eq])
    rcases hB11_classify k px hpx_int with ⟨x_old, hx_old_cp, hx_old_core⟩ | hpx_out
    · rcases hhit with ⟨y, hyx, hyEq⟩ | hother
      · set py : Euc 2 := swarmW04GCoreParam (r_e k) y
        have hpy_int : py ∈ parabLensInt2D := swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 y)
        have hpxy_ne : px ≠ py := fun h => hyx (Subtype.ext (swarmW04G_injective_coreParam (hr0 k) (hr4 k) h.symm))
        have hW_eq : (F.W k).wCore px = (F.W k).wCore py := by rwa [hD₀_core, hD₀_core] at hyEq
        rcases hB11_classify k py hpy_int with ⟨y_old, hy_old_cp, hy_old_core⟩ | hpy_out
        · have hyx_old : y_old ≠ x_old := fun h => hpxy_ne (by rw [← hx_old_cp, ← hy_old_cp, h])
          rw [← hx_old_cp]
          exact B11.D₀_hits_in_subLens k x_old (Or.inl ⟨y_old, hyx_old, hx_old_core.trans (hW_eq.trans hy_old_core.symm)⟩)
        · exact False.elim (hself_outer py px hpy_int hpx_int hpxy_ne.symm hW_eq.symm hpy_out)
      · rw [hD₀_core] at hother
        rw [← hx_old_cp]
        refine B11.D₀_hits_in_subLens k x_old (Or.inr ?_)
        rwa [hx_old_core]
    · rcases hhit with ⟨y, hyx, hyEq⟩ | hother
      · set py : Euc 2 := swarmW04GCoreParam (r_e k) y
        have hpy_int : py ∈ parabLensInt2D := swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 y)
        have hpxy_ne : px ≠ py := fun h => hyx (Subtype.ext (swarmW04G_injective_coreParam (hr0 k) (hr4 k) h.symm))
        have hW_eq : (F.W k).wCore px = (F.W k).wCore py := by rwa [hD₀_core, hD₀_core] at hyEq
        exact False.elim (hself_outer px py hpx_int hpy_int hpxy_ne hW_eq hpx_out)
      · rw [hD₀_core] at hother
        exact False.elim (houter_bad px hpx_int hpx_out hother)
  -- Verify `D₀_GP0` for each `k` via standalone helper
  have hD₀_GP0 : ∀ k, SwarmW04EDiscGP0 A (D₀ k) := fun k =>
    swarmW14_build_D0_GP0 B11 k (hr0 k) (hr4 k) (outerCollar k) (hcol_sub_N k) rfl (D₀ k) rfl
      (hD₀_core k) (hD₀_rng k) (fun p => hext_bij k _ (swarmW04G_handleToEuc4_mem_omega p))
      (hSubLens_core k) (hD₀_hits k)
  have hcol_disj_corner : ∀ k l,
      Disjoint ((cornerChart k).chart.scaledEmbed ''
          (DiffTop.cliffordTubularNhd 1 ∪ Set.range swarmModelMeridianA.framing ∪
            Set.range swarmModelMeridianB.framing))
        (Set.range (outerCollar l).collarMap) := by
    intro k l
    have hfun : (cornerChart k).chart.scaledEmbed =
        fun z => (B11.cornerChart k).chart.scaledEmbed (((1 / 8 : ℝ) * s_c k) • z) := by
      ext z; dsimp only [cornerChart, swarmW14RescaleTransverseChart]
      exact swarmW14RescaleChart_scaledEmbed _ _ _ _ z
    rw [hfun]
    have hsub_m1 : ∀ z ∈ Metric.thickening (r_cap k) parabLensBdry4D,
        topTwistDiffeo (F.W k).m z ∈
          Metric.thickening (δ_m1 k) parabLensBdry4D ∩ Metric.thickening (F.ρ_cl k) parabLensBdry4D :=
      fun z hz =>
        ⟨Metric.thickening_mono ((min_le_right _ _).trans (min_le_left _ _)) _ (htw_maps k hz),
         Metric.thickening_mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) _
           (htw_maps k hz)⟩
    exact (hmod_disj_col k l ((1 / 8 : ℝ) * s_c k) (mul_pos (by norm_num) (hs_c_pos k)) (by linarith [hs_c_le k])
      (by dsimp only [ε_c] at hε_c_ρc; nlinarith [hε_c_ρc k, hε_c_pos k])
      (δ_m1 k) hsub_m1 (by simpa only [mul_assoc] using hδ_m1_disj k)).mono_left
      (Set.image_mono Set.subset_union_left)
  have hcol_disj_slip_all : ∀ k l,
      Disjoint ((slipChart k).chart.scaledEmbed ''
          (DiffTop.cliffordTubularNhd 1 ∪ Set.range swarmModelMeridianA.framing ∪
            Set.range swarmModelMeridianB.framing ∪ swarmW14SymShieldSet))
        (Set.range (outerCollar l).collarMap) := by
    intro k l
    have hfun : (slipChart k).chart.scaledEmbed =
        fun z => (B11.cornerChart k).chart.scaledEmbed (((7 / 4 : ℝ) * s_c k) • z) := by
      ext z; dsimp only [slipChart, swarmW14RescaleTransverseChart]
      exact swarmW14RescaleChart_scaledEmbed _ _ _ _ z
    rw [hfun]
    have hsub_m2 : ∀ z ∈ Metric.thickening (r_cap k) parabLensBdry4D,
        topTwistDiffeo (F.W k).m z ∈
          Metric.thickening (δ_m2 k) parabLensBdry4D ∩ Metric.thickening (F.ρ_cl k) parabLensBdry4D :=
      fun z hz =>
        ⟨Metric.thickening_mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) _
           (htw_maps k hz),
         Metric.thickening_mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) _
           (htw_maps k hz)⟩
    exact hmod_disj_col k l ((7 / 4 : ℝ) * s_c k) (mul_pos (by norm_num) (hs_c_pos k)) (by linarith [hs_c_le k])
      (by
        have := hε_c_ρc k; dsimp only [ε_c] at this
        nlinarith [B11.hε_c_pos k, hs_c_pos k])
      (δ_m2 k) hsub_m2 (by simpa only [mul_assoc] using hδ_m2_disj k)
  have hcol_disj_slip : ∀ k l,
      Disjoint ((slipChart k).chart.scaledEmbed ''
          (DiffTop.cliffordTubularNhd 1 ∪ Set.range swarmModelMeridianA.framing ∪
            Set.range swarmModelMeridianB.framing))
        (Set.range (outerCollar l).collarMap) := fun k l =>
    (hcol_disj_slip_all k l).mono_left (Set.image_mono Set.subset_union_left)
  have hcol_disj_slip_shield : ∀ k l,
      Disjoint ((slipChart k).chart.scaledEmbed '' swarmW14SymShieldSet)
        (Set.range (outerCollar l).collarMap) := fun k l =>
    (hcol_disj_slip_all k l).mono_left (Set.image_mono Set.subset_union_right)
  -- Assemble `SwarmW14PreCleanBundle`
  exact ⟨{
    B11 := B11
    s_c := s_c
    hs_c_pos := hs_c_pos
    hs_c_le := hs_c_le
    ε_c := ε_c
    hε_c_eq := fun _ => rfl
    hε_c_ρc := hε_c_ρc
    hε_c_margin := hε_c_margin
    cornerChart := cornerChart
    slipChart := slipChart
    corner_scaledEmbed_eq := fun k z => by
      dsimp only [cornerChart, swarmW14RescaleTransverseChart]
      exact swarmW14RescaleChart_scaledEmbed _ _ _ _ z
    slip_scaledEmbed_eq := fun k z => by
      dsimp only [slipChart, swarmW14RescaleTransverseChart]
      exact swarmW14RescaleChart_scaledEmbed _ _ _ _ z
    corner_imgBall_eq := fun k => by
      dsimp only [cornerChart, swarmW14RescaleTransverseChart]
      exact swarmW14RescaleChart_imgBall_eq _ _ _ _
    slip_imgBall_eq := fun k => by
      dsimp only [slipChart, swarmW14RescaleTransverseChart]
      exact swarmW14RescaleChart_imgBall_eq _ _ _ _
    corner_imgBall_sub_slip := fun k => by
      dsimp only [cornerChart, slipChart, swarmW14RescaleTransverseChart]
      rw [swarmW14RescaleChart_imgBall_eq, swarmW14RescaleChart_imgBall_eq]
      exact Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hs_c_pos k]))
    slip_imgBall_sub_B11 := fun k => by
      dsimp only [slipChart, swarmW14RescaleTransverseChart]
      rw [swarmW14RescaleChart_imgBall_eq]
      exact Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hs_c_le k]))
    slip_imgBall_sub_B11_img := fun k => by
      dsimp only [slipChart, swarmW14RescaleTransverseChart]
      exact swarmW14RescaleChart_imgBall_subset _ _ _ _
    col := col
    hcol_D := rfl
    hcol_N := fun _ => rfl
    hcol_Φ := fun _ => rfl
    hcol_orient := fun _ => rfl
    hcol_r_e_lt_corner := fun k => lt_trans (lt_of_le_of_lt (hr_cap_le k) (hrc_cor k)) (by linarith [hε_c_pos k])
    hcol_r_e_lt_cor := fun k => lt_of_le_of_lt (hr_cap_le k) (hrc_cor k)
    hcol_r_e_le_top := hr_top_le
    hcol_r_e_lt_δin := fun k => lt_of_le_of_lt (hr_cap_le k) (hrc_δin k)
    hcol_collarExt_eq_W := hce_eq_W
    hcol_disj_Z_fill := hcol_disj_Z
    hcol_disj_foreign_W := hcol_disj_forW
    hcol_disj_own_subLens := hcol_disj_ownSub
    hcol_disj_corner_models := hcol_disj_corner
    hcol_disj_slip_models := hcol_disj_slip
    hcol_disj_slip_symShield := hcol_disj_slip_shield
    hcol_sub_lens_coreParam := hSubLens_core
    δ_s := δ_s_raw
    hδ_s_pos := hδs_pos
    hδ_s_lt := hδs_lt
    hδ_s_r1 := fun k side => (hr_cap_le k).trans (hrc_δs k side).1
    hδ_s_r2 := fun k side =>
      (sq_le_sq' (by linarith [hr0 k, hr_cap_le k]) (hr_cap_le k)).trans (hrc_δs k side).2
    hδ_s_avoid_dual := hδs_dual
    hδ_s_avoid_subHits := hδs_subHits
    hδ_s_lt_merA := fun k => lt_trans (hδs_mA k false rfl)
      (by linarith [mul_pos (hε_c_pos k) swarmW14_meridianNormalA_pos.2.2.1])
    hδ_s_lt_merB := fun k => lt_trans (hδs_mB k true rfl)
      (by linarith [mul_pos (hε_c_pos k) swarmW14_meridianNormalB_pos.2.2.1])
    hδ_s_lt_merA_cor := fun k => hδs_mA k false rfl
    hδ_s_lt_merB_cor := fun k => hδs_mB k true rfl
    R := R
    excision := excision
    b₀ := b₀
    b₀_map_eq := fun _ => rfl
    D₀ := D₀
    D₀_core_eq := hD₀_core
    D₀_range_sub_W := hD₀_rng
    D₀_bij := fun k p => hext_bij k _ (swarmW04G_handleToEuc4_mem_omega p)
    D₀_inner_match := fun k p hp => by
      have hp7 : (7 / 16 : ℝ) ≤ ‖((preparedInnerHandle p hp).1 : Euc 2)‖ := by
        change (7 / 16 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hp4 : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2; linarith
      change (outerCollar k).collarMap p = extD₀ k (handleToEuc4 (preparedInnerHandle p hp))
      rw [hBand_eq_collarExt k (preparedInnerHandle p hp) hp7, ← heq k p]
      congr 1; apply euc4_ext <;> simp [preparedInnerHandle, handleToEuc4, euc2ProdToEuc4, smul_smul]
    D₀_band_inj := fun k p q hp hq hEq => by
      change extD₀ k (handleToEuc4 p) = extD₀ k (handleToEuc4 q) at hEq
      rw [hBand_eq_collarExt k p hp, hBand_eq_collarExt k q hq] at hEq
      have hce := hinj k (hBand_to_colDom p hp) (hBand_to_colDom q hq) hEq
      have h1 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hce
      have h2 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hce
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
      exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) h1))
        (Subtype.ext h2)
    D₀_band_own_clear := fun k p hp hp1 ⟨q, hq, hEq⟩ => by
      change (outerCollar k).collarMap q = extD₀ k (handleToEuc4 p) at hEq
      rw [hBand_eq_collarExt k p hp, ← heq k q] at hEq
      have hce := hinj k (outerCollarAnnulus_mem_close2CollarDomain q) (hBand_to_colDom p hp) hEq
      have h1 := congrArg (fun z : Euc4 => norm (euc4ToEuc2Prod z).1) hce
      rw [euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      have hq' : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := hq; linarith
    D₀_band_foreign_clear := fun k l hkl p hp hmem => by
      change extD₀ k (handleToEuc4 p) ∈ Set.range (outerCollar l).collarMap at hmem
      rw [hBand_eq_collarExt k p hp] at hmem
      exact Set.disjoint_left.mp (F.N_pw hkl)
        (interior_subset (hsubN k ⟨_, hBand_to_colDom p hp, rfl⟩)) (hcol_sub_N l hmem)
    D₀_band_eq_collarExt := hBand_eq_collarExt
    D₀_band_disj_own_subLens := fun k p hp => by
      have hmem_env : (D₀ k).framing p ∈ F.Φ_col k '' Metric.thickening (δ_env k) parabLensBdry4D := by
        change extD₀ k (handleToEuc4 p) ∈ _
        rw [hBand_eq_collarExt k p hp, hdef k _]
        have hth : close2CollarEmbed (r_e k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))) ∈
            Metric.thickening (r_cap k) parabLensBdry4D :=
          Metric.thickening_mono (hr_cap_le k) _
            (close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) (hBand_to_colDom p hp))
        exact ⟨_, Metric.thickening_mono (min_le_left _ _) _ (htw_maps k hth), rfl⟩
      exact Set.disjoint_left.mp ((hδ_env_disj k).mono_right Set.subset_union_right) hmem_env
    D₀_band_disj_foreign_W := fun k l hkl p hp => by
      have hmem_env : (D₀ k).framing p ∈ F.Φ_col k '' Metric.thickening (δ_env k) parabLensBdry4D := by
        change extD₀ k (handleToEuc4 p) ∈ _
        rw [hBand_eq_collarExt k p hp, hdef k _]
        have hth : close2CollarEmbed (r_e k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))) ∈
            Metric.thickening (r_cap k) parabLensBdry4D :=
          Metric.thickening_mono (hr_cap_le k) _
            (close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) (hBand_to_colDom p hp))
        exact ⟨_, Metric.thickening_mono (min_le_left _ _) _ (htw_maps k hth), rfl⟩
      exact Set.disjoint_left.mp ((hδ_env_disj k).mono_right
        (((Set.subset_iUnion (fun q : {q : F.D.κ // q ≠ k} => (F.W q.1).wCore '' parabLens2D) ⟨l, hkl.symm⟩).trans
          Set.subset_union_right).trans Set.subset_union_left)) hmem_env
    D₀_band_disj_Z_fill := fun k p hp => by
      have hmem_env : (D₀ k).framing p ∈ F.Φ_col k '' Metric.thickening (δ_env k) parabLensBdry4D := by
        change extD₀ k (handleToEuc4 p) ∈ _
        rw [hBand_eq_collarExt k p hp, hdef k _]
        have hth : close2CollarEmbed (r_e k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))) ∈
            Metric.thickening (r_cap k) parabLensBdry4D :=
          Metric.thickening_mono (hr_cap_le k) _
            (close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) (hBand_to_colDom p hp))
        exact ⟨_, Metric.thickening_mono (min_le_left _ _) _ (htw_maps k hth), rfl⟩
      exact Set.disjoint_left.mp ((hδ_env_disj k).mono_right
        (Set.subset_union_left.trans Set.subset_union_left)) hmem_env
    D₀_GP0 := hD₀_GP0
    D₀_hits_in_subLens := hD₀_hits
  }⟩

end PreCleanBundle

end Poincare4DModern.Core
