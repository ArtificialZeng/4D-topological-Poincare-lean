import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_02_TightWhitneySmooth4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Helper — Module 03D1A: `C⁰`-Close Inner Generic Disc & Thin Collar Gluing
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03D1A_C0CloseInnerDisc4D`)

Provides the four clean building blocks needed to upgrade `03D1`'s band-margin Whitney re-smoothing
with **pointwise `C⁰`-closeness** `∀ p ∈ parabLens2D, dist (W.wCore p) (f_core p) < δ_C0`:
1. `v6attack_lensInnerMap_dist_close3LensFillParam`:
   Uniform linear bound `dist (lensInnerMap ε u) (close3LensFillParam ⟨u, hu⟩) ≤ 5 * ε` on `ClosedD2`.
2. `v6attack_glue_disc_and_boundary_homotopy_thin`:
   Split-radius `r_s ∈ (0, 1)` variant of `swarm_glue_disc_and_boundary_homotopy` with explicit
   branch formulas on `‖w.1‖ ≤ r_s` and `r_s ≤ ‖w.1‖`.
3. `v6attack_collarTwistMap_core_dist_le_all`:
   Global `≤ 81 * lam_box` displacement bound for `collarTwistMap m lam_box` on `parabLens2D`.
4. `v6attack_close3_inner_generic_immersed_disc_of_fill_c0`:
   `C⁰`-close upgrade of `exists_close3_inner_generic_immersed_disc_of_fill` returning pointwise
   `dist (g u) (D_raw u) < δ_c0` on `closedBall 0 1`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace unitInterval
open Set Filter Topology
open Poincare4DModern.DiffTop Poincare4DModern.Outer

namespace Poincare4DModern.Core

section C0CloseHelpers

private lemma v6_contDiffAt_chart_comp_of_contMDiffAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {k : ℕ} {f : Euc k → M} {z : Euc k}
    (hf : ContMDiffAt (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc4)) ∞ f z) :
    ContDiffAt ℝ ∞ (chartAt Euc4 (f z) ∘ f) z := by
  have h := (contMDiffAt_iff.mp hf).2
  simpa [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
    contDiffWithinAt_univ] using h

/-- Uniform `5 * ε` closeness between `lensInnerMap ε u` and `close3LensFillParam ⟨u, hu⟩`
for ALL `u ∈ closedBall 0 1` and `0 < ε < 1 / 4`! -/
theorem v6attack_lensInnerMap_dist_close3LensFillParam
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    {u : Euc 2} (hu : u ∈ Metric.closedBall (0 : Euc 2) 1) :
    dist (lensInnerMap ε u) (close3LensFillParam ⟨u, hu⟩) ≤ 5 * ε := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
    have h1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have h2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hu0_abs : |u 0| ≤ 1 := by
    have : u 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (u 0)]
  have hu1_abs : |u 1| ≤ 1 := by
    have : u 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 0)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (u 1)]
  set a : ℝ := 1 - u 0 ^ 2
  have ha0 : 0 ≤ a := by dsimp [a]; nlinarith [sq_nonneg (u 1)]
  have ha1 : a ≤ 1 := by dsimp [a]; nlinarith [sq_nonneg (u 0)]
  have hsqa_le1 : Real.sqrt a ≤ 1 := by
    rw [Real.sqrt_le_one]; exact ha1
  have hu1_le_sqa : |u 1| ≤ Real.sqrt a := by
    rw [← Real.sqrt_sq (abs_nonneg (u 1))]
    exact Real.sqrt_le_sqrt (by rw [sq_abs]; dsimp [a]; linarith)
  set D : ℝ := Real.sqrt (a + ε ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hε0])
  have hsqa_le_D : Real.sqrt a ≤ D := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  have hD_le : D ≤ Real.sqrt a + ε := by
    rw [show D = Real.sqrt (a + ε ^ 2) from rfl, Real.sqrt_le_left (by positivity)]
    have hsqa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
    nlinarith [Real.sqrt_nonneg a, hε0]
  have hd0 : |lensInnerMap ε u 0 - close3LensFillParam ⟨u, hu⟩ 0| ≤ ε := by
    have hEq : lensInnerMap ε u 0 - close3LensFillParam ⟨u, hu⟩ 0 = -(ε * u 0) := by
      simp [lensInnerMap, close3LensFillParam]; ring
    rw [hEq, abs_neg, abs_mul, abs_of_pos hε0]
    nlinarith [hu0_abs, hε0]
  have hd1 : |lensInnerMap ε u 1 - close3LensFillParam ⟨u, hu⟩ 1| ≤ 4 * ε := by
    have hnum_eq : 1 - ((1 - ε) * u 0) ^ 2 = a + (2 * ε - ε ^ 2) * u 0 ^ 2 := by
      dsimp [a]; ring
    have hEq : lensInnerMap ε u 1 - close3LensFillParam ⟨u, hu⟩ 1 =
        u 1 * (a / D - Real.sqrt a) - u 1 * (ε * a / D) +
        u 1 * ((1 - ε) * (2 * ε - ε ^ 2) * u 0 ^ 2 / D) := by
      simp only [lensInnerMap, close3LensFillParam, WithLp.ofLp_toLp, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      change (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) / D * u 1 - u 1 * Real.sqrt a = _
      rw [hnum_eq]
      field_simp [hD_pos.ne']
      ring
    have ht1 : |u 1 * (a / D - Real.sqrt a)| ≤ ε := by
      have ha_div : a / D - Real.sqrt a = -(Real.sqrt a / D * (D - Real.sqrt a)) := by
        have hsqa2 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0
        field_simp [hD_pos.ne']; nlinarith
      rw [ha_div, abs_mul, abs_neg, abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg a) hD_pos.le),
        abs_of_nonneg (sub_nonneg.mpr hsqa_le_D)]
      have hfrac : Real.sqrt a / D ≤ 1 := (div_le_one hD_pos).mpr hsqa_le_D
      have hdiff : D - Real.sqrt a ≤ ε := by linarith
      have h1 : Real.sqrt a / D * (D - Real.sqrt a) ≤ 1 * ε :=
        mul_le_mul hfrac hdiff (sub_nonneg.mpr hsqa_le_D) zero_le_one
      have h2 : |u 1| * (Real.sqrt a / D * (D - Real.sqrt a)) ≤ 1 * ε :=
        mul_le_mul hu1_abs (by linarith) (mul_nonneg (div_nonneg (Real.sqrt_nonneg a) hD_pos.le)
          (sub_nonneg.mpr hsqa_le_D)) zero_le_one
      linarith
    have ht2 : |u 1 * (ε * a / D)| ≤ ε := by
      have ha_le : a / D ≤ 1 := by
        rw [div_le_one hD_pos]
        calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha0).symm
          _ ≤ 1 * D := mul_le_mul hsqa_le1 hsqa_le_D (Real.sqrt_nonneg a) zero_le_one
          _ = D := one_mul D
      rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg hε0.le ha0) hD_pos.le)]
      have h1 : ε * a / D = ε * (a / D) := by ring
      rw [h1]
      have h2 : ε * (a / D) ≤ ε * 1 := mul_le_mul_of_nonneg_left ha_le hε0.le
      have h3 : |u 1| * (ε * (a / D)) ≤ 1 * ε :=
        mul_le_mul hu1_abs (by linarith) (mul_nonneg hε0.le (div_nonneg ha0 hD_pos.le)) zero_le_one
      linarith
    have ht3 : |u 1 * ((1 - ε) * (2 * ε - ε ^ 2) * u 0 ^ 2 / D)| ≤ 2 * ε := by
      have hcoeff_nn : 0 ≤ (1 - ε) * (2 * ε - ε ^ 2) * u 0 ^ 2 := by
        have h1 : 0 ≤ 1 - ε := by linarith
        have h2 : 0 ≤ 2 * ε - ε ^ 2 := by nlinarith
        positivity
      have hcoeff_le : (1 - ε) * (2 * ε - ε ^ 2) * u 0 ^ 2 ≤ 2 * ε := by
        have h1 : (1 - ε) * (2 * ε - ε ^ 2) ≤ 2 * ε := by nlinarith [sq_nonneg ε]
        have hu02 : u 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
        nlinarith [sq_nonneg (u 0), h1]
      rw [abs_mul, abs_of_nonneg (div_nonneg hcoeff_nn hD_pos.le)]
      have hre : |u 1| * ((1 - ε) * (2 * ε - ε ^ 2) * u 0 ^ 2 / D) =
          (|u 1| / D) * ((1 - ε) * (2 * ε - ε ^ 2) * u 0 ^ 2) := by ring
      rw [hre]
      have hratio : |u 1| / D ≤ 1 := (div_le_one hD_pos).mpr (hu1_le_sqa.trans hsqa_le_D)
      have h1 : (|u 1| / D) * ((1 - ε) * (2 * ε - ε ^ 2) * u 0 ^ 2) ≤ 1 * (2 * ε) :=
        mul_le_mul hratio hcoeff_le hcoeff_nn zero_le_one
      linarith
    rw [hEq]
    have htri1 := abs_add_le (u 1 * (a / D - Real.sqrt a) - u 1 * (ε * a / D))
      (u 1 * ((1 - ε) * (2 * ε - ε ^ 2) * u 0 ^ 2 / D))
    have htri2 := abs_sub (u 1 * (a / D - Real.sqrt a)) (u 1 * (ε * a / D))
    linarith
  rw [dist_eq_norm]
  have hsq_dist : ‖lensInnerMap ε u - close3LensFillParam ⟨u, hu⟩‖ ^ 2 =
      |lensInnerMap ε u 0 - close3LensFillParam ⟨u, hu⟩ 0| ^ 2 +
      |lensInnerMap ε u 1 - close3LensFillParam ⟨u, hu⟩ 1| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (lensInnerMap ε u - close3LensFillParam ⟨u, hu⟩),
    abs_nonneg (lensInnerMap ε u 0 - close3LensFillParam ⟨u, hu⟩ 0),
    abs_nonneg (lensInnerMap ε u 1 - close3LensFillParam ⟨u, hu⟩ 1),
    hsq_dist, hd0, hd1, hε0]

/-- Split-radius `r_s ∈ (0, 1)` collar gluing of a continuous disc `D_bdry` and boundary homotopy
`H` from `γ_cut` (`t = 0`) to `D_bdry|_{S¹}` (`t = 1`), with explicit formulas on `‖w.1‖ ≤ r_s`
and `r_s ≤ ‖w.1‖`! -/
theorem v6attack_glue_disc_and_boundary_homotopy_thin
    {X : Type*} [TopologicalSpace X]
    {r_s : ℝ} (hrs0 : 0 < r_s) (hrs1 : r_s < 1)
    (D_bdry : C(ClosedD2, X)) (γ_cut : C(BoundaryS1, X))
    (H : C(unitInterval × BoundaryS1, X))
    (hH0 : ∀ z : BoundaryS1, H (0, z) = γ_cut z)
    (hH1 : ∀ z : BoundaryS1, H (1, z) = D_bdry (boundaryS1ToD2 z)) :
    ∃ D_in : C(ClosedD2, X),
      (∀ z : BoundaryS1, D_in (boundaryS1ToD2 z) = γ_cut z) ∧
      (∀ (w : ClosedD2) (hw : ‖(w.1 : Euc 2)‖ ≤ r_s),
        D_in w = D_bdry ⟨(1 / r_s) • w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hrs0),
            one_div_mul_eq_div]
          exact (div_le_one hrs0).mpr hw⟩) ∧
      (∀ (w : ClosedD2) (hw : r_s ≤ ‖(w.1 : Euc 2)‖),
        ∃ t : unitInterval,
          D_in w = H (t, ⟨‖(w.1 : Euc 2)‖⁻¹ • w.1, by
            have hpos : 0 < ‖(w.1 : Euc 2)‖ := lt_of_lt_of_le hrs0 hw
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩)) ∧
      (∀ w : ClosedD2, D_in w ∈ Set.range D_bdry ∨ D_in w ∈ Set.range H) := by
  have h1mrs : 0 < 1 - r_s := sub_pos.mpr hrs1
  let clampIn : ClosedD2 → ClosedD2 := fun w =>
    ⟨(1 / max r_s ‖(w.1 : Euc 2)‖) • w.1, by
      have hpos : 0 < max r_s ‖(w.1 : Euc 2)‖ := lt_of_lt_of_le hrs0 (le_max_left _ _)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos),
        one_div_mul_eq_div, div_le_one hpos]
      exact le_max_right _ _⟩
  have hclamp_cont : Continuous clampIn :=
    Continuous.subtype_mk
      ((continuous_const.div (continuous_const.max continuous_subtype_val.norm) fun w =>
        (lt_of_lt_of_le hrs0 (le_max_left _ _)).ne').smul continuous_subtype_val) _
  let tParam : ClosedD2 → unitInterval := fun w =>
    ⟨max 0 (min 1 ((1 - ‖(w.1 : Euc 2)‖) / (1 - r_s))),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have ht_cont : Continuous tParam :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_const.min
        ((continuous_const.sub continuous_subtype_val.norm).div_const (1 - r_s)))) _
  let zProj : ClosedD2 → BoundaryS1 := fun w =>
    if h : 0 < ‖(w.1 : Euc 2)‖ then
      ⟨‖(w.1 : Euc 2)‖⁻¹ • w.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos h, inv_mul_cancel₀ h.ne']⟩
    else ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  let S₁ : Set ClosedD2 := {w : ClosedD2 | ‖(w.1 : Euc 2)‖ ≤ r_s}
  let S₂ : Set ClosedD2 := {w : ClosedD2 | r_s ≤ ‖(w.1 : Euc 2)‖}
  have hS₁_cl : IsClosed S₁ := isClosed_le continuous_subtype_val.norm continuous_const
  have hS₂_cl : IsClosed S₂ := isClosed_le continuous_const continuous_subtype_val.norm
  have hz_cont_S2 : ContinuousOn zProj S₂ := by
    have hcont : ContinuousOn (fun w : ClosedD2 => ‖(w.1 : Euc 2)‖⁻¹ • w.1) S₂ :=
      (continuousOn_inv₀.comp continuous_subtype_val.norm.continuousOn fun w hw =>
        (lt_of_lt_of_le hrs0 hw).ne').smul continuous_subtype_val.continuousOn
    rw [continuousOn_iff_continuous_domRestrict]
    have hval : Continuous (fun w : S₂ => (zProj w.1).1) :=
      (continuousOn_iff_continuous_domRestrict.mp hcont).congr fun w => by
        dsimp only [Set.domRestrict_apply, zProj]
        rw [dite_eq_left (lt_of_lt_of_le hrs0 w.2)]
    exact Continuous.subtype_mk hval _
  let f : ClosedD2 → X := fun w =>
    if ‖(w.1 : Euc 2)‖ ≤ r_s then D_bdry (clampIn w) else H (tParam w, zProj w)
  have hagree : ∀ w : ClosedD2, ‖(w.1 : Euc 2)‖ = r_s → D_bdry (clampIn w) = H (tParam w, zProj w) := by
    intro w hw
    have ht1 : tParam w = 1 := by
      apply Subtype.ext
      change max 0 (min 1 ((1 - ‖(w.1 : Euc 2)‖) / (1 - r_s))) = 1
      rw [hw, div_self h1mrs.ne', min_self, max_eq_right zero_le_one]
    have hcl_eq : clampIn w = boundaryS1ToD2 (zProj w) := by
      apply Subtype.ext
      change (1 / max r_s ‖(w.1 : Euc 2)‖) • w.1 = (zProj w).1
      dsimp only [zProj]; rw [dite_eq_left (by linarith)]
      change (1 / max r_s ‖(w.1 : Euc 2)‖) • w.1 = ‖(w.1 : Euc 2)‖⁻¹ • w.1
      rw [hw, max_self, one_div]
    rw [ht1, hH1, hcl_eq]
  have hf_cont : Continuous f := by
    have hf1 : ContinuousOn f S₁ :=
      (D_bdry.continuous.comp hclamp_cont).continuousOn.congr fun w hw => by
        dsimp only [f]; exact ite_eq_left hw
    have hf2 : ContinuousOn f S₂ :=
      (H.continuous.comp_continuousOn (ht_cont.continuousOn.prodMk hz_cont_S2)).congr fun w hw => by
        dsimp only [f]
        by_cases hle : ‖(w.1 : Euc 2)‖ ≤ r_s
        · rw [ite_eq_left hle]; exact hagree w (le_antisymm hle hw)
        · exact ite_eq_right hle
    have h := hf1.union_of_isClosed hf2 hS₁_cl hS₂_cl
    rw [show S₁ ∪ S₂ = Set.univ by ext w; simp [S₁, S₂, le_total]] at h
    exact continuousOn_univ.mp h
  refine ⟨⟨f, hf_cont⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    have hnz : ‖(boundaryS1ToD2 z).1‖ = 1 := norm_eq_one_of_boundaryS1 z
    change f (boundaryS1ToD2 z) = γ_cut z
    dsimp only [f]
    rw [ite_eq_right (not_le.mpr (by linarith))]
    have ht0 : tParam (boundaryS1ToD2 z) = 0 := by
      apply Subtype.ext
      change max 0 (min 1 ((1 - ‖(boundaryS1ToD2 z).1‖) / (1 - r_s))) = 0
      rw [hnz, sub_self, zero_div, min_eq_right zero_le_one, max_self]
    have hz_eq : zProj (boundaryS1ToD2 z) = z := by
      apply Subtype.ext
      dsimp only [zProj]
      rw [dite_eq_left (by linarith)]
      change (‖(boundaryS1ToD2 z).1‖⁻¹ • (boundaryS1ToD2 z).1) = z.1
      rw [hnz, inv_one, one_smul]; rfl
    rw [ht0, hz_eq, hH0]
  · intro w hw
    change f w = _
    dsimp only [f]; rw [ite_eq_left hw]
    congr 1; apply Subtype.ext
    change (1 / max r_s ‖(w.1 : Euc 2)‖) • w.1 = (1 / r_s) • w.1
    rw [max_eq_left hw]
  · intro w hw
    change ∃ t : unitInterval, f w = _
    by_cases hle : ‖(w.1 : Euc 2)‖ ≤ r_s
    · have heq : ‖(w.1 : Euc 2)‖ = r_s := le_antisymm hle hw
      refine ⟨tParam w, ?_⟩
      dsimp only [f]; rw [ite_eq_left hle, hagree w heq]
      congr 2; apply Subtype.ext; dsimp only [zProj]; rw [dite_eq_left (lt_of_lt_of_le hrs0 hw)]
    · refine ⟨tParam w, ?_⟩
      dsimp only [f]; rw [ite_eq_right hle]
      congr 2; apply Subtype.ext; dsimp only [zProj]; rw [dite_eq_left (lt_of_lt_of_le hrs0 hw)]
  · intro w
    change f w ∈ Set.range D_bdry ∨ f w ∈ Set.range H
    dsimp only [f]; split_ifs
    · exact Or.inl ⟨clampIn w, rfl⟩
    · exact Or.inr ⟨(tParam w, zProj w), rfl⟩

/-- Global `≤ 81 * lam_box` displacement bound for `collarTwistMap m lam_box` on `parabLens2D`. -/
theorem v6attack_collarTwistMap_core_dist_le_all
    (m : ℤ) {lam_box : ℝ} (hlam0 : 0 < lam_box)
    {p : Euc 2} (hp : p ∈ parabLens2D) :
    dist (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ≤ 81 * lam_box := by
  let z : Euc4 := WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]
  by_cases htop : 0 < p 1 ∧ |p 0| < 1 / 4 ∧ 1 - p 0 ^ 2 - p 1 ≤ 34 * lam_box
  · rcases htop with ⟨hp1, _, h34⟩
    have hcl := multiBdyTwist4D_core_close m hlam0 (p 0) (1 - p 0 ^ 2 - p 1)
      (by linarith only [hp.2.2]) (by linarith only [h34, hlam0])
    unfold collarTwistMap; rw [ite_eq_left (by simpa using hp1)]
    have harg : (WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 1,
        1 - (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 1 ^ 2 - (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 2,
        (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 0, (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 3] : Euc4) =
        WithLp.toLp 2 ![p 0, 1 - p 0 ^ 2 - p 1, (0 : ℝ), 0] := by ext i; fin_cases i <;> simp
    rw [harg, dist_eq_norm]
    set w := multiBdyTwist4D m lam_box (WithLp.toLp 2 ![p 0, 1 - p 0 ^ 2 - p 1, (0 : ℝ), 0])
    have hw0 : w 0 = p 0 := by
      by_cases hm : m = 0
      · dsimp only [w]; unfold multiBdyTwist4D; rw [ite_eq_left hm]; rfl
      · dsimp only [w]; unfold multiBdyTwist4D; rw [ite_eq_right hm]; dsimp only
        cases h : (List.finRange m.natAbs).find? _ with
        | none => rfl
        | some r =>
          dsimp only
          have hn_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
          have hw_ne : (1 / (2 * (m.natAbs : ℝ))) ≠ 0 := by positivity
          set c_r := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))
          set w_x := 1 / (2 * (m.natAbs : ℝ))
          have hloc_eq : (WithLp.toLp 2 ![((WithLp.toLp 2 ![p 0, 1 - p 0 ^ 2 - p 1, (0 : ℝ), 0] : Euc4) 0 - c_r) / w_x,
              (WithLp.toLp 2 ![p 0, 1 - p 0 ^ 2 - p 1, (0 : ℝ), 0] : Euc4) 1 / lam_box,
              (WithLp.toLp 2 ![p 0, 1 - p 0 ^ 2 - p 1, (0 : ℝ), 0] : Euc4) 2 / lam_box,
              (WithLp.toLp 2 ![p 0, 1 - p 0 ^ 2 - p 1, (0 : ℝ), 0] : Euc4) 3 / lam_box] : Euc4) =
              WithLp.toLp 2 ![(p 0 - c_r) / w_x, (1 - p 0 ^ 2 - p 1) / lam_box, (0 : ℝ), 0] := by
            ext i; fin_cases i <;> simp
          have hpre : bdyTwistPreRot (if 0 ≤ m then 1 else -1)
              (WithLp.toLp 2 ![(p 0 - c_r) / w_x, (1 - p 0 ^ 2 - p 1) / lam_box, (0 : ℝ), 0]) =
              WithLp.toLp 2 ![(p 0 - c_r) / w_x, (1 - p 0 ^ 2 - p 1) / lam_box, 0, 0] := by
            ext i; fin_cases i <;> simp [bdyTwistPreRot]
          have hcm0 : (bdyTwistCollarMap (if 0 ≤ m then 1 else -1) 1
              (WithLp.toLp 2 ![(p 0 - c_r) / w_x, (1 - p 0 ^ 2 - p 1) / lam_box, (0 : ℝ), 0])) 0 = (p 0 - c_r) / w_x := by
            rw [bdyTwistCollarMap, hpre]; rfl
          change c_r + w_x * (bdyTwistCollarMap (if 0 ≤ m then 1 else -1) 1 _) 0 = p 0
          rw [hloc_eq, hcm0, mul_div_cancel₀ _ hw_ne]; ring
    have hnorm_eq : ‖topBoxToParab w - z‖ =
        ‖w - WithLp.toLp 2 ![p 0, (0 : ℝ), 1 - p 0 ^ 2 - p 1, 0]‖ := by
      have hsq : ‖topBoxToParab w - z‖ ^ 2 =
          ‖w - WithLp.toLp 2 ![p 0, (0 : ℝ), 1 - p 0 ^ 2 - p 1, 0]‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        simp only [z, PiLp.sub_apply, topBoxToParab, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Real.norm_eq_abs, sq_abs, hw0]
        ring
      nlinarith only [hsq, norm_nonneg (topBoxToParab w - z),
        norm_nonneg (w - WithLp.toLp 2 ![p 0, (0 : ℝ), 1 - p 0 ^ 2 - p 1, 0])]
    rw [hnorm_eq]; exact hcl
  · have hfix : collarTwistMap m lam_box z = z := by
      by_cases hp1 : 0 < p 1
      · by_cases hp0 : |p 0| < 1 / 4
        · have hgt : 34 * lam_box < 1 - p 0 ^ 2 - p 1 := by
            by_contra hle; exact htop ⟨hp1, hp0, not_lt.mp hle⟩
          rw [collarTwistMap_eq_rotNormalMap m hlam0 (by simpa [z] using hgt)]
          unfold rotNormalMap; rw [ite_eq_left (by simpa [z] using hp1)]
          ext i; fin_cases i <;> simp [z]
        · exact collarTwistMap_eq_self_of_abs_ge m hlam0.ne' (by simpa [z] using not_lt.mp hp0)
      · unfold collarTwistMap; exact ite_eq_right (by simpa [z] using hp1)
    change dist (collarTwistMap m lam_box z) z ≤ 81 * lam_box
    rw [hfix, dist_self]; linarith

set_option maxHeartbeats 1200000 in
/-- **`C⁰`-Close Inner Generic Immersed Disc From Cut Fill**:
Upgrades `exists_close3_inner_generic_immersed_disc_of_fill` with an explicit `C⁰`-closeness bound
`δ_c0 > 0` to the glued continuous disc `D_raw` on all of `closedBall 0 1`! -/
theorem v6attack_close3_inner_generic_immersed_disc_of_fill_c0
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    {δ_loop δ_fill δ_1 : ControlRadius}
    (hδ_loop_le : ∀ t, δ_loop t ≤ δ_fill t)
    (hδ_chain : ∀ t, δ_fill t ≤ chainControlRadius δ_1 2 (by omega) t)
    {K_fill : Set M} (hK_fill : IsClosed K_fill)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_small : HasControlDiameter r δ_loop (Φ_col '' Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_int_disj : Disjoint (Φ_col '' (parabLensInt4D ∩ Metric.thickening ρ_c parabLensBdry4D)) K_fill)
    {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ min (ρ_c / 64) (1 / 32))
    {B : ℕ} {surf : Fin B → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C : ℕ} {K_c : Fin C → Set (Euc 1)} {curve : Fin C → Euc 1 → M}
    (hKc_cpt : ∀ c, IsCompact (K_c c))
    (hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c))
    (D_in : C(ClosedD2, M))
    (hDin_bdy_M : ∀ z : BoundaryS1, D_in (boundaryS1ToD2 z) =
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε ((1 - ε ^ 2 / 2) • (z.1 : Euc 2)) 0,
        lensInnerMap ε ((1 - ε ^ 2 / 2) • (z.1 : Euc 2)) 1, 0]))
    (hDin_disj_K : Disjoint (Set.range D_in) K_fill)
    (hDin_small_M : HasControlDiameter r δ_fill (Set.range D_in))
    {δ_c0 : ℝ} (hδc0 : 0 < δ_c0) :
    ∃ (g : Euc 2 → M) (V : Set (Euc 2)),
      IsOpen V ∧ Metric.closedBall (0 : Euc 2) 1 ⊆ V ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V ∧
      (∀ u ∈ V, 1 - ε ^ 2 / 8 ≤ ‖u‖ →
        g u = Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0])) ∧
      Disjoint (g '' Metric.closedBall (0 : Euc 2) 1) (K_fill ∪ Φ_col '' parabLensBdry4D) ∧
      HasControlDiameter r δ_1 (g '' Metric.closedBall (0 : Euc 2) 1) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldImmersionAt 2 4 g x) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, x ≠ y →
        IsManifoldTransverseAt 4 g g x y) ∧
      {p : Euc 2 × Euc 2 | p.1 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ p.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, x ≠ y →
        g x = g y → ‖x‖ < 1 ∧ ‖y‖ < 1) ∧
      (∀ (j : Fin B), ∀ x ∈ Metric.closedBall (0 : Euc 2) (1 - ε ^ 2 / 4),
        ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 g (surf j) x y) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) (1 - ε ^ 2 / 4), g x ∉ P_pts) ∧
      (∀ (c : Fin C), ∀ x ∈ Metric.closedBall (0 : Euc 2) (1 - ε ^ 2 / 4), ∀ t ∈ K_c c, g x ≠ curve c t) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        (∀ hle : ‖u‖ ≤ 1 - ε ^ 2 / 2,
          dist (g u) (D_in ⟨(1 / (1 - ε ^ 2 / 2)) • u, by
            have hrc : 0 < 1 - ε ^ 2 / 2 := by nlinarith [hε_le.trans (min_le_right _ _)]
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hrc),
              one_div_mul_eq_div]
            exact (div_le_one hrc).mpr hle⟩) < δ_c0) ∧
        (1 - ε ^ 2 / 2 ≤ ‖u‖ →
          dist (g u) (Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0])) < δ_c0)) := by
  classical
  have hε_rho : ε ≤ ρ_c / 64 := hε_le.trans (min_le_left _ _)
  have hε_32 : ε ≤ 1 / 32 := hε_le.trans (min_le_right _ _)
  have hε1 : ε < 1 / 8 := by linarith
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε_sq_small : ε ^ 2 < 1 / 100 := by nlinarith
  let r_cut : ℝ := 1 - ε ^ 2 / 2
  have hr_cut_pos : 0 < r_cut := by dsimp [r_cut]; linarith
  have hr_cut_lt1 : r_cut < 1 := by dsimp [r_cut]; linarith
  let embL : Euc 2 → Euc4 := fun u => WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0]
  have hembL_dom : ∀ u : Euc 2, ‖u‖ ≤ 1 + ε ^ 2 / 4 → u 0 ^ 2 < 1 + ε ^ 2 ∧ ((1 - ε) * u 0) ^ 2 < 1 := by
    intro u hu
    have hu0 : |u 0| ≤ 1 + ε ^ 2 / 4 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2) : |u 0| ≤ ‖u‖).trans hu
    constructor
    · rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0), hε_sq_small, hε_sq_pos]
    · have h1 : |(1 - ε) * u 0| < 1 := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)]; nlinarith [hε0, hε_32, hε_sq_small]
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 - ε) * u 0)]
  have hembL_thick_unit : ∀ u : Euc 2, 1 - ε ^ 2 ≤ ‖u‖ → ‖u‖ ≤ 1 →
      embL u ∈ Metric.thickening (ρ_c / 4) parabLensBdry4D := fun u hu1 hu2 => by
    have hp_lens : lensInnerMap ε u ∈ parabLens2D := by
      have h := lensInnerMap_mem_intLens hε0 (by linarith) (mem_closedBall_zero_iff.mpr hu2)
      exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    have hout : lensInnerMap ε u ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := by
      rintro ⟨v, hv, hEq⟩
      have hvu := lensInnerMap_injOn hε0 (by linarith) (hembL_dom v (by have := mem_ball_zero_iff.mp hv; linarith))
        (hembL_dom u (by linarith)) hEq
      have : ‖u‖ < 1 - ε ^ 2 := by rw [← hvu]; exact mem_ball_zero_iff.mp hv
      linarith
    obtain ⟨q, hq, hpq⟩ := lensInnerMap_compl_close_bdry hε0 hε1 hp_lens hout
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0], ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩
    have hdist : dist (embL u) (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) = dist (lensInnerMap ε u) q := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖embL u - WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]‖ ^ 2 = ‖lensInnerMap ε u - q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [embL]
      nlinarith [norm_nonneg (embL u - WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]), norm_nonneg (lensInnerMap ε u - q)]
    rw [hdist]; linarith
  have hembL_sm : ContDiffOn ℝ ∞ embL {u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2} := by
    have hL := lensInnerMap_contDiffOn hε0
    have hpi : ContDiffOn ℝ ∞ (fun u : Euc 2 => fun k : Fin 4 => embL u k) {u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2} := by
      rw [contDiffOn_pi]; intro k; fin_cases k
      · exact contDiffOn_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hL
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hL
      · exact contDiffOn_const
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn hpi
  have hρ_ext_ex : ∃ δ_ext : ℝ, 0 < δ_ext ∧ δ_ext ≤ ε ^ 2 / 16 ∧
      ∀ u : Euc 2, 1 - ε ^ 2 ≤ ‖u‖ → ‖u‖ ≤ 1 + δ_ext →
        embL u ∈ Metric.thickening (ρ_c / 2) parabLensBdry4D := by
    let A1 : Set (Euc 2) := {u : Euc 2 | 1 - ε ^ 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
    have hA1_cpt : IsCompact A1 := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun u hu => mem_closedBall_zero_iff.mpr hu.2)
    have hUdom : IsOpen {u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const
    have hopen : IsOpen ({u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2} ∩ embL ⁻¹' Metric.thickening (ρ_c / 2) parabLensBdry4D) :=
      hembL_sm.continuousOn.isOpen_inter_preimage hUdom Metric.isOpen_thickening
    have hsub : A1 ⊆ {u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2} ∩ embL ⁻¹' Metric.thickening (ρ_c / 2) parabLensBdry4D :=
      fun u hu => ⟨(hembL_dom u (by linarith [hu.2])).1,
        Metric.thickening_mono (by linarith) _ (hembL_thick_unit u hu.1 hu.2)⟩
    obtain ⟨δ_e, hδe_pos, hδe_sub⟩ := hA1_cpt.exists_thickening_subset_open hopen hsub
    refine ⟨min (δ_e / 2) (ε ^ 2 / 16), lt_min (half_pos hδe_pos) (by positivity), min_le_right _ _, fun u hu1 hu2 => ?_⟩
    by_cases hle1 : ‖u‖ ≤ 1
    · exact (hsub ⟨hu1, hle1⟩).2
    · push Not at hle1
      have hu_pos : 0 < ‖u‖ := lt_trans zero_lt_one hle1
      let u1 : Euc 2 := ‖u‖⁻¹ • u
      have hu1_norm : ‖u1‖ = 1 := by
        dsimp only [u1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      have hu1_A1 : u1 ∈ A1 := ⟨by rw [hu1_norm]; linarith, hu1_norm.le⟩
      have hdist : dist u u1 < δ_e := by
        rw [dist_eq_norm]
        have hdiff : u - u1 = (1 - ‖u‖⁻¹) • u := by dsimp only [u1]; module
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hle1))]
        have hEq : (1 - ‖u‖⁻¹) * ‖u‖ = ‖u‖ - 1 := by field_simp [hu_pos.ne']
        rw [hEq]; linarith [min_le_left (δ_e / 2) (ε ^ 2 / 16)]
      exact (hδe_sub (Metric.mem_thickening_iff.mpr ⟨u1, hu1_A1, hdist⟩)).2
  obtain ⟨δ_ext, hδext_pos, hδext_le, hembL_ext_thick⟩ := hρ_ext_ex
  have hγ_avoid : ∀ z : BoundaryS1, Φ_col (embL (r_cut • z.1)) ∉ K_fill := fun z => by
    have hnorm : ‖r_cut • (z.1 : Euc 2)‖ = r_cut := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_cut_pos, mem_sphere_zero_iff_norm.mp z.2, mul_one]
    have hint : embL (r_cut • z.1) ∈ parabLensInt4D := by
      have h := lensInnerMap_mem_intLens hε0 (by linarith) (mem_closedBall_zero_iff.mpr (by rw [hnorm]; exact hr_cut_lt1.le))
      exact ⟨rfl, rfl, h.1, h.2.1, h.2.2⟩
    have hth : embL (r_cut • z.1) ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith) _
        (hembL_thick_unit (r_cut • z.1) (by rw [hnorm]; dsimp [r_cut]; linarith) (by rw [hnorm]; exact hr_cut_lt1.le))
    exact Set.disjoint_left.mp hΦ_int_disj ⟨embL (r_cut • z.1), ⟨hint, hth⟩, rfl⟩
  let γ_cut : C(BoundaryS1, {y : M // y ∉ K_fill}) :=
    ⟨fun z => ⟨Φ_col (embL (r_cut • z.1)), hγ_avoid z⟩, by
      refine Continuous.subtype_mk ?_ _
      have hsc : Continuous (fun z : BoundaryS1 => r_cut • (z.1 : Euc 2)) :=
        (continuous_const : Continuous fun _ : BoundaryS1 => r_cut).smul continuous_subtype_val
      have hemb_cont : Continuous (fun z : BoundaryS1 => embL (r_cut • z.1)) :=
        hembL_sm.continuousOn.comp_continuous hsc fun z => by
          have hn : ‖r_cut • (z.1 : Euc 2)‖ = r_cut := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_cut_pos, mem_sphere_zero_iff_norm.mp z.2, mul_one]
          exact (hembL_dom _ (by rw [hn]; linarith)).1
      exact hΦ_sm.continuousOn.comp_continuous hemb_cont fun z => by
        have hn : ‖r_cut • (z.1 : Euc 2)‖ = r_cut := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_cut_pos, mem_sphere_zero_iff_norm.mp z.2, mul_one]
        exact Metric.thickening_mono (by linarith) _
          (hembL_thick_unit _ (by rw [hn]; dsimp [r_cut]; linarith) (by rw [hn]; exact hr_cut_lt1.le))⟩
  let D_in_sub : C(ClosedD2, {y : M // y ∉ K_fill}) :=
    ⟨fun w => ⟨D_in w, fun hK => Set.disjoint_left.mp hDin_disj_K ⟨w, rfl⟩ hK⟩,
      D_in.continuous.subtype_mk _⟩
  have hDin_bdy : ∀ z : BoundaryS1, D_in_sub (boundaryS1ToD2 z) = γ_cut z := fun z =>
    Subtype.ext (hDin_bdy_M z)
  have hDin_small : HasControlDiameter (fun x : {y : M // y ∉ K_fill} => r x.1) δ_fill (Set.range D_in_sub) := by
    rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩
    exact hDin_small_M (D_in w₁) ⟨w₁, rfl⟩ (D_in w₂) ⟨w₂, rfl⟩
  let clampIn : Euc 2 → ClosedD2 := fun u =>
    ⟨(1 / max r_cut ‖u‖) • u, by
      have hpos : 0 < max r_cut ‖u‖ := lt_of_lt_of_le hr_cut_pos (le_max_left _ _)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos),
        one_div_mul_eq_div, div_le_one hpos]
      exact le_max_right _ _⟩
  have hclamp_cont : Continuous clampIn := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_const.div (continuous_const.max continuous_norm) fun u =>
      (lt_of_lt_of_le hr_cut_pos (le_max_left _ _)).ne').smul continuous_id
  let squash : Euc 2 → Euc 2 := fun u =>
    if ‖u‖ ≤ 1 + δ_ext then u else ((1 + δ_ext) / ‖u‖) • u
  have hsq_norm : ∀ u : Euc 2, ‖squash u‖ ≤ 1 + δ_ext := fun u => by
    dsimp only [squash]; split_ifs with h
    · exact h
    · have hp : 0 < ‖u‖ := lt_trans (by linarith) (not_le.mp h)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hp), div_mul_cancel₀ _ hp.ne']
  have hsq_ge : ∀ u : Euc 2, r_cut ≤ ‖u‖ → r_cut ≤ ‖squash u‖ := fun u hu => by
    dsimp only [squash]; split_ifs with h
    · exact hu
    · have hp : 0 < ‖u‖ := lt_trans (by linarith) (not_le.mp h)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hp), div_mul_cancel₀ _ hp.ne']; linarith
  have hsq_cont : Continuous squash := by
    let S₁ : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 + δ_ext}
    let S₂ : Set (Euc 2) := {u : Euc 2 | 1 + δ_ext ≤ ‖u‖}
    have h1 : ContinuousOn squash S₁ := continuousOn_id.congr fun u hu => by
      dsimp only [squash]; exact ite_eq_left hu
    have h2 : ContinuousOn squash S₂ :=
      ((continuousOn_const.div continuous_norm.continuousOn fun u hu =>
        (lt_of_lt_of_le (by linarith : (0 : ℝ) < 1 + δ_ext) hu).ne').smul continuousOn_id).congr fun u hu => by
        dsimp only [squash]; by_cases hle : ‖u‖ ≤ 1 + δ_ext
        · rw [ite_eq_left hle]; have h : ‖u‖ = 1 + δ_ext := le_antisymm hle hu
          change u = ((1 + δ_ext) / ‖u‖) • u
          rw [h, div_self (by linarith), one_smul]
        · exact ite_eq_right hle
    have hcont := h1.union_of_isClosed h2 (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
    rw [show S₁ ∪ S₂ = Set.univ by ext u; simp [S₁, S₂, le_total]] at hcont
    exact continuousOn_univ.mp hcont
  let D_raw : Euc 2 → M := fun u =>
    if ‖u‖ ≤ r_cut then (D_in_sub (clampIn u)).1 else Φ_col (embL (squash u))
  have hDraw_agree : ∀ u : Euc 2, ‖u‖ = r_cut → (D_in_sub (clampIn u)).1 = Φ_col (embL (squash u)) := fun u hu => by
    have hsq_u : squash u = u := by dsimp only [squash]; rw [ite_eq_left (by linarith)]
    let z : BoundaryS1 := ⟨r_cut⁻¹ • u, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_cut_pos, hu,
        inv_mul_cancel₀ hr_cut_pos.ne']⟩
    have hcl_eq : clampIn u = boundaryS1ToD2 z := by
      ext i; simp [clampIn, boundaryS1ToD2, z, hu, one_div]
    rw [hcl_eq, hDin_bdy z, hsq_u]
    change Φ_col (embL (r_cut • (r_cut⁻¹ • u))) = Φ_col (embL u)
    rw [smul_smul, mul_inv_cancel₀ hr_cut_pos.ne', one_smul]
  have hDraw_cont : Continuous D_raw := by
    let C₁ : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ r_cut}
    let C₂ : Set (Euc 2) := {u : Euc 2 | r_cut ≤ ‖u‖}
    have hf1 : ContinuousOn D_raw C₁ :=
      (continuous_subtype_val.comp (D_in_sub.continuous.comp hclamp_cont)).continuousOn.congr fun u hu => by
        dsimp only [D_raw]; exact ite_eq_left hu
    have hf2 : ContinuousOn D_raw C₂ := by
      have hemb_c : ContinuousOn (fun u => embL (squash u)) C₂ :=
        hembL_sm.continuousOn.comp hsq_cont.continuousOn fun u _ => (hembL_dom (squash u) (by linarith [hsq_norm u])).1
      refine (hΦ_sm.continuousOn.comp hemb_c fun u hu =>
        Metric.thickening_mono (by linarith) _
          (hembL_ext_thick (squash u) (by have := hsq_ge u hu; dsimp [r_cut] at this; linarith) (hsq_norm u))).congr fun u hu => ?_
      dsimp only [D_raw]; by_cases hle : ‖u‖ ≤ r_cut
      · rw [ite_eq_left hle]; exact hDraw_agree u (le_antisymm hle hu)
      · exact ite_eq_right hle
    have hcont := hf1.union_of_isClosed hf2 (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
    rw [show C₁ ∪ C₂ = Set.univ by ext u; simp [C₁, C₂, le_total]] at hcont
    exact continuousOn_univ.mp hcont
  have hDraw_disjK : Disjoint (D_raw '' Metric.closedBall (0 : Euc 2) 1) K_fill := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hxK
    dsimp only [D_raw] at hxK; split_ifs at hxK with hle
    · exact (D_in_sub (clampIn u)).2 hxK
    · have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      have hsq_u : squash u = u := by dsimp only [squash]; rw [ite_eq_left (by linarith)]
      rw [hsq_u] at hxK
      have hint : embL u ∈ parabLensInt4D := by
        have h := lensInnerMap_mem_intLens hε0 (by linarith) hu
        exact ⟨rfl, rfl, h.1, h.2.1, h.2.2⟩
      have hth : embL u ∈ Metric.thickening ρ_c parabLensBdry4D :=
        Metric.thickening_mono (by linarith) _
          (hembL_thick_unit u (by have := not_le.mp hle; dsimp [r_cut] at this; linarith) hu1)
      exact Set.disjoint_left.mp hΦ_int_disj ⟨embL u, ⟨hint, hth⟩, rfl⟩ hxK
  have hDraw_small : HasControlDiameter r δ_1 (D_raw '' Metric.closedBall (0 : Euc 2) 1) := by
    let p_anchor : M := Φ_col (embL (WithLp.toLp 2 ![r_cut, (0 : ℝ)]))
    have hu0_norm : ‖(WithLp.toLp 2 ![r_cut, (0 : ℝ)] : Euc 2)‖ = r_cut := by
      have hsq : ‖(WithLp.toLp 2 ![r_cut, (0 : ℝ)] : Euc 2)‖ ^ 2 = r_cut ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![r_cut, (0 : ℝ)] : Euc 2), hr_cut_pos]
    have hpa_in : p_anchor ∈ Set.range (fun z : ClosedD2 => (D_in_sub z).1) := by
      refine ⟨clampIn (WithLp.toLp 2 ![r_cut, (0 : ℝ)]), ?_⟩
      have hsq_u : squash (WithLp.toLp 2 ![r_cut, (0 : ℝ)]) = WithLp.toLp 2 ![r_cut, (0 : ℝ)] := by
        dsimp only [squash]; rw [ite_eq_left (by rw [hu0_norm]; linarith)]
      change (D_in_sub (clampIn (WithLp.toLp 2 ![r_cut, (0 : ℝ)]))).1 = p_anchor
      rw [hDraw_agree _ hu0_norm, hsq_u]
    have hpa_col : p_anchor ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D :=
      ⟨embL (WithLp.toLp 2 ![r_cut, (0 : ℝ)]), Metric.thickening_mono (by linarith) _
        (hembL_thick_unit _ (by rw [hu0_norm]; dsimp [r_cut]; linarith) (by rw [hu0_norm]; exact hr_cut_lt1.le)), rfl⟩
    have hhop : ∀ x ∈ D_raw '' Metric.closedBall (0 : Euc 2) 1,
        dist (r x) (r p_anchor) < δ_fill (r x) ∧ dist (r p_anchor) (r x) < δ_fill (r p_anchor) := by
      rintro _ ⟨u, hu, rfl⟩
      dsimp only [D_raw]; split_ifs with hle
      · rcases hpa_in with ⟨za, hza⟩
        constructor
        · rw [← hza]; exact hDin_small (D_in_sub (clampIn u)) ⟨clampIn u, rfl⟩ (D_in_sub za) ⟨za, rfl⟩
        · rw [← hza]; exact hDin_small (D_in_sub za) ⟨za, rfl⟩ (D_in_sub (clampIn u)) ⟨clampIn u, rfl⟩
      · have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
        have hsq_u : squash u = u := by dsimp only [squash]; rw [ite_eq_left (by linarith)]
        rw [hsq_u]
        have hx_col : Φ_col (embL u) ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D :=
          ⟨embL u, Metric.thickening_mono (by linarith) _
            (hembL_thick_unit u (by have := not_le.mp hle; dsimp [r_cut] at this; linarith) hu1), rfl⟩
        exact ⟨lt_of_lt_of_le (hΦ_small _ hx_col _ hpa_col) (hδ_loop_le _),
          lt_of_lt_of_le (hΦ_small _ hpa_col _ hx_col) (hδ_loop_le _)⟩
    refine hasControlDiameter_of_chain (N := 2) (by omega) fun x hx y hy => ?_
    obtain ⟨hx1, _⟩ := hhop x hx
    obtain ⟨_, hy2⟩ := hhop y hy
    refine ⟨![x, p_anchor, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact lt_of_lt_of_le hx1 (hδ_chain (r x))
    · exact lt_of_lt_of_le hy2 (hδ_chain (r p_anchor))
  let V₀ : Set (Euc 2) := {u : Euc 2 | r_cut < ‖u‖ ∧ ‖u‖ < 1 + δ_ext}
  let A_sm : Set (Euc 2) := {u : Euc 2 | 1 - 3 * ε ^ 2 / 8 ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + δ_ext / 2}
  have hV₀_open : IsOpen V₀ :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAsm_cl : IsClosed A_sm :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hAsm_sub : A_sm ⊆ V₀ := fun u hu => ⟨by dsimp [r_cut]; linarith [hu.1], by linarith [hu.2]⟩
  have hDraw_V0 : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_raw V₀ := by
    have hEq : Set.EqOn D_raw (Φ_col ∘ embL) V₀ := fun u hu => by
      dsimp only [D_raw]; rw [ite_eq_right (not_le.mpr hu.1)]
      have hsq_u : squash u = u := by dsimp only [squash]; rw [ite_eq_left hu.2.le]
      rw [hsq_u]; rfl
    have hemb_V0 : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ embL V₀ :=
      (hembL_sm.mono fun u hu => (hembL_dom u (by linarith [hu.2])).1).contMDiffOn
    exact (hΦ_sm.comp hemb_V0 fun u hu =>
      Metric.thickening_mono (by linarith) _
        (hembL_ext_thick u (by have h1 : r_cut < ‖u‖ := hu.1; dsimp [r_cut] at h1; linarith) hu.2.le)).congr hEq
  obtain ⟨D_sm, V, hV_open, hD2V, _, _, hDsm_sm, hDsm_fix, hDsm_disjK, hDsm_small, hDsm_close⟩ :=
    exists_smooth_disc_approx_controlled_4d hr hK_fill hDraw_cont hDraw_disjK hDraw_small
      hAsm_cl hV₀_open hAsm_sub hDraw_V0 (half_pos hδc0)
  let r₁ : ℝ := 1 - ε ^ 2 / 4
  let r₂ : ℝ := 1 - ε ^ 2 / 8
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt1 : r₂ < 1 := by dsimp [r₂]; linarith
  have hDsm_eq_col : ∀ u : Euc 2, 1 - 3 * ε ^ 2 / 8 ≤ ‖u‖ → ‖u‖ ≤ 1 + δ_ext / 2 → D_sm u = Φ_col (embL u) := fun u h1 h2 => by
    rw [hDsm_fix u ⟨h1, h2⟩]; dsimp only [D_raw]; rw [ite_eq_right (not_le.mpr (by dsimp [r_cut]; linarith))]
    have hsq_u : squash u = u := by dsimp only [squash]; rw [ite_eq_left (by linarith)]
    rw [hsq_u]
  have hDsm_col_imm : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, r₁ ≤ ‖u‖ → IsManifoldImmersionAt 2 4 D_sm u := by
    intro u hu1 hu_ge
    have hu_le : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu1
    have hU : IsOpen {z : Euc 2 | 1 - 3 * ε ^ 2 / 8 < ‖z‖ ∧ ‖z‖ < 1 + δ_ext / 2} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have huU : u ∈ {z : Euc 2 | 1 - 3 * ε ^ 2 / 8 < ‖z‖ ∧ ‖z‖ < 1 + δ_ext / 2} :=
      ⟨by dsimp [r₁] at hu_ge; linarith, by linarith⟩
    have hev : (chartAt Euc4 (D_sm u) ∘ D_sm) =ᶠ[𝓝 u] (chartAt Euc4 (Φ_col (embL u)) ∘ Φ_col ∘ embL) := by
      have hEq_u : D_sm u = Φ_col (embL u) := hDsm_eq_col u (by linarith [huU.1]) (by linarith [huU.2])
      rw [hEq_u]
      exact Filter.eventually_of_mem (hU.mem_nhds huU) fun z hz => by
        change chartAt Euc4 (Φ_col (embL u)) (D_sm z) = chartAt Euc4 (Φ_col (embL u)) (Φ_col (embL z))
        rw [hDsm_eq_col z hz.1.le hz.2.le]
    have hmem_th : embL u ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith) _
        (hembL_thick_unit u (by dsimp [r₁] at hu_ge; linarith) hu_le)
    have hdom_u := hembL_dom u (by linarith)
    have hd_emb : DifferentiableAt ℝ embL u := by
      have hUdom : IsOpen {z : Euc 2 | z 0 ^ 2 < 1 + ε ^ 2} :=
        isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const
      exact ((hembL_sm.contDiffAt (hUdom.mem_nhds hdom_u.1))).differentiableAt (by simp)
    have hd_Φ : DifferentiableAt ℝ (chartAt Euc4 (Φ_col (embL u)) ∘ Φ_col) (embL u) :=
      (v6_contDiffAt_chart_comp_of_contMDiffAt (hΦ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hmem_th))).differentiableAt (by simp)
    have hchain : fderiv ℝ (chartAt Euc4 (Φ_col (embL u)) ∘ Φ_col ∘ embL) u =
        (fderiv ℝ (chartAt Euc4 (Φ_col (embL u)) ∘ Φ_col) (embL u)).comp (fderiv ℝ embL u) :=
      (hd_Φ.hasFDerivAt.comp u hd_emb.hasFDerivAt).fderiv
    have hemb_inj : Function.Injective (fderiv ℝ embL u) := by
      have hL_bij := lensInnerMap_bijective_fderiv hε0 (by linarith) hdom_u.1 hdom_u.2
      let proj12 : Euc4 →L[ℝ] Euc 2 :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun k : Fin 2 =>
            if k = 0 then EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
            else EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))
      have hcomp_L : proj12 ∘ embL = lensInnerMap ε := by
        funext z; ext i; fin_cases i <;> simp [proj12, embL]
      have hfd_L : proj12.comp (fderiv ℝ embL u) = fderiv ℝ (lensInnerMap ε) u := by
        have h1 := (proj12.hasFDerivAt.comp u hd_emb.hasFDerivAt).fderiv
        rw [hcomp_L] at h1; exact h1.symm
      intro a b hab
      apply hL_bij.1
      have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hfd_L
      have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hfd_L
      dsimp only [ContinuousLinearMap.comp_apply] at h1 h2
      rw [← h1, ← h2, hab]
    show Function.Injective (fderiv ℝ (chartAt Euc4 (D_sm u) ∘ D_sm) u)
    rw [hev.fderiv_eq, hchain]
    exact (hΦ_bij (embL u) hmem_th).1.comp hemb_inj
  have hDsm_col_inj : Set.InjOn D_sm {u : Euc 2 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    intro u hu v hv hEq
    rw [hDsm_eq_col u (by dsimp [r₁] at hu; linarith [hu.1]) (by linarith [hu.2]),
      hDsm_eq_col v (by dsimp [r₁] at hv; linarith [hv.1]) (by linarith [hv.2])] at hEq
    have hmem_u : embL u ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith) _
        (hembL_thick_unit u (by dsimp [r₁] at hu; linarith [hu.1]) hu.2)
    have hmem_v : embL v ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith) _
        (hembL_thick_unit v (by dsimp [r₁] at hv; linarith [hv.1]) hv.2)
    have hemb_eq := hΦ_inj hmem_u hmem_v hEq
    have hL_eq : lensInnerMap ε u = lensInnerMap ε v := by
      ext i; fin_cases i
      · simpa [embL] using congrArg (fun w : Euc4 => w 1) hemb_eq
      · simpa [embL] using congrArg (fun w : Euc4 => w 2) hemb_eq
    exact lensInnerMap_injOn hε0 (by linarith) (hembL_dom u (by linarith [hu.2]))
      (hembL_dom v (by linarith [hv.2])) hL_eq
  let K_arc : Set (Euc 1) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
  have hKarc_cpt : IsCompact K_arc := by
    have hEq : K_arc = (fun t : ℝ => (WithLp.toLp 2 ![t] : Euc 1)) '' Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      ext v; constructor
      · intro hv; exact ⟨v 0, hv, by ext i; fin_cases i; rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [hEq]
    have hcont : Continuous (fun t : ℝ => (WithLp.toLp 2 ![t] : Euc 1)) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun i => by fin_cases i; exact continuous_id)
    exact isCompact_Icc.image hcont
  let cF : Euc 1 → M := fun t => Φ_col (parabSheetF (WithLp.toLp 2 ![Real.sin (t 0), (0 : ℝ)]))
  let cG : Euc 1 → M := fun t => Φ_col (parabSheetG (WithLp.toLp 2 ![(0 : ℝ), Real.sin (t 0)]))
  have hcF_sm : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ cF := by
    have h1 : ContDiff ℝ ∞ (fun t : Euc 1 => parabSheetF (WithLp.toLp 2 ![Real.sin (t 0), (0 : ℝ)])) :=
      parabSheetF_contDiff.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
        fin_cases k
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
        · exact contDiff_const))
    exact hΦ_sm.comp_contMDiff h1.contMDiff fun t =>
      Metric.mem_thickening_iff.mpr ⟨parabSheetF (WithLp.toLp 2 ![Real.sin (t 0), (0 : ℝ)]),
        ⟨rfl, rfl, Real.abs_sin_le_one (t 0), Or.inl rfl⟩, by simpa using hρc0⟩
  have hcG_sm : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ cG := by
    have h1 : ContDiff ℝ ∞ (fun t : Euc 1 => parabSheetG (WithLp.toLp 2 ![(0 : ℝ), Real.sin (t 0)])) :=
      parabSheetG_contDiff.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
        fin_cases k
        · exact contDiff_const
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff))
    exact hΦ_sm.comp_contMDiff h1.contMDiff fun t =>
      Metric.mem_thickening_iff.mpr ⟨parabSheetG (WithLp.toLp 2 ![(0 : ℝ), Real.sin (t 0)]),
        ⟨rfl, rfl, Real.abs_sin_le_one (t 0), Or.inr rfl⟩, by simpa using hρc0⟩
  let K_c1 : Fin (C + 1) → Set (Euc 1) := Fin.snoc K_c K_arc
  let curve1 : Fin (C + 1) → Euc 1 → M := Fin.snoc curve cF
  let K_c2 : Fin (C + 2) → Set (Euc 1) := Fin.snoc K_c1 K_arc
  let curve2 : Fin (C + 2) → Euc 1 → M := Fin.snoc curve1 cG
  have hKc2_cpt : ∀ c : Fin (C + 2), IsCompact (K_c2 c) := fun c =>
    Fin.lastCases (by simpa [K_c2, Fin.snoc_last] using hKarc_cpt)
      (fun c1 => Fin.lastCases (by simpa [K_c2, K_c1, Fin.snoc_castSucc, Fin.snoc_last] using hKarc_cpt)
        (fun j => by simpa [K_c2, K_c1, Fin.snoc_castSucc] using hKc_cpt j) c1) c
  have hcurve2_sm : ∀ c : Fin (C + 2), ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve2 c) := fun c =>
    Fin.lastCases (by simpa [curve2, Fin.snoc_last] using hcG_sm)
      (fun c1 => Fin.lastCases (by simpa [curve2, curve1, Fin.snoc_castSucc, Fin.snoc_last] using hcF_sm)
        (fun j => by simpa [curve2, curve1, Fin.snoc_castSucc] using hcurve_sm j) c1) c
  let A_col1 : Set (Euc 2) := {u : Euc 2 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hAcol1_cpt : IsCompact A_col1 := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun u hu => mem_closedBall_zero_iff.mpr hu.2)
  have hBdry_cpt : IsCompact (Φ_col '' parabLensBdry4D) :=
    isCompact_parabLensBdry4D.image_of_continuousOn
      (hΦ_sm.continuousOn.mono fun q hq => Metric.mem_thickening_iff.mpr ⟨q, hq, by simpa using hρc0⟩)
  have hAcol_disj_bdry : Disjoint (D_sm '' A_col1) (Φ_col '' parabLensBdry4D) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨q, hq, hEq⟩
    rw [hDsm_eq_col u (by have h1 : r₁ ≤ ‖u‖ := hu.1; dsimp [r₁] at h1; linarith) (by linarith [hu.2])] at hEq
    have hmem_u : embL u ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith) _
        (hembL_thick_unit u (by have h1 : r₁ ≤ ‖u‖ := hu.1; dsimp [r₁] at h1; linarith) hu.2)
    have hmem_q : q ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.mem_thickening_iff.mpr ⟨q, hq, by simpa using hρc0⟩
    have hemb_q : embL u = q := hΦ_inj hmem_u hmem_q hEq.symm
    have hint := lensInnerMap_mem_intLens hε0 (by linarith) (mem_closedBall_zero_iff.mpr hu.2)
    rcases hq.2.2.2 with hbot | htop
    · have h1 : embL u 1 = q 1 := congrArg (fun w : Euc4 => w 1) hemb_q
      have h2 : embL u 2 = q 2 := congrArg (fun w : Euc4 => w 2) hemb_q
      change lensInnerMap ε u 0 = q 1 at h1; change lensInnerMap ε u 1 = q 2 at h2
      rw [← h1] at hbot; linarith [hint.2.1]
    · have h1 : embL u 1 = q 1 := congrArg (fun w : Euc4 => w 1) hemb_q
      have h2 : embL u 2 = q 2 := congrArg (fun w : Euc4 => w 2) hemb_q
      change lensInnerMap ε u 0 = q 1 at h1; change lensInnerMap ε u 1 = q 2 at h2
      rw [← h1] at htop; linarith [hint.2.2]
  obtain ⟨ε_bdry, hεbdry_pos, hεbdry_sub⟩ :=
    (hAcol1_cpt.image_of_continuousOn (hDsm_sm.continuousOn.mono fun u hu => hD2V (mem_closedBall_zero_iff.mpr hu.2))).exists_thickening_subset_open
      hBdry_cpt.isClosed.isOpen_compl (Set.subset_compl_iff_disjoint_right.mpr hAcol_disj_bdry)
  obtain ⟨g, hg_sm, hg_fix, hg_cl, hg_disjK, hg_small, hg_imm, hg_self, hg_fin, hg_dp_open,
    hg_surf, hg_pts, hg_curve2⟩ :=
    exists_rel_generic_immersion_2_4 hr hK_fill hr₁_pos hr₁₂ hr₂_lt1 hV_open hD2V hDsm_sm
      hDsm_disjK hDsm_small hDsm_col_imm hDsm_col_inj hsurf_sm hP_fin hKc2_cpt hcurve2_sm
      (lt_min hεbdry_pos (half_pos hδc0))
  let V' : Set (Euc 2) := V ∩ Metric.ball (0 : Euc 2) (1 + δ_ext / 2)
  have hV'_open : IsOpen V' := hV_open.inter Metric.isOpen_ball
  have hD2V' : Metric.closedBall (0 : Euc 2) 1 ⊆ V' := fun u hu =>
    ⟨hD2V hu, Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith [mem_closedBall_zero_iff.mp hu])⟩
  have hg_disj_all : Disjoint (g '' Metric.closedBall (0 : Euc 2) 1) (K_fill ∪ Φ_col '' parabLensBdry4D) := by
    rw [Set.disjoint_union_right]
    refine ⟨hg_disjK, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨q, hq, hEq⟩
    by_cases hu1 : ‖u‖ ≤ r₁
    · have hq1_le : |q 1| ≤ 1 := hq.2.2.1
      let θ : ℝ := Real.arcsin (q 1)
      have hθ_mem : (WithLp.toLp 2 ![θ] : Euc 1) ∈ K_arc := by
        change θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
        exact ⟨Real.neg_pi_div_two_le_arcsin (q 1), Real.arcsin_le_pi_div_two (q 1)⟩
      have hsin_θ : Real.sin θ = q 1 := Real.sin_arcsin (abs_le.mp hq1_le).1 (abs_le.mp hq1_le).2
      rcases hq.2.2.2 with hbot | htop
      · have hq_eq : q = parabSheetF (WithLp.toLp 2 ![Real.sin θ, (0 : ℝ)]) := by
          ext i; fin_cases i <;> simp [parabSheetF, hq.1, hq.2.1, hsin_θ, hbot]
        have hcF_eq : curve2 (Fin.last C).castSucc (WithLp.toLp 2 ![θ]) = Φ_col q := by
          simp only [curve2, curve1, Fin.snoc_castSucc, Fin.snoc_last]; rw [hq_eq]; rfl
        exact hg_curve2 (Fin.last C).castSucc u (mem_closedBall_zero_iff.mpr hu1) (WithLp.toLp 2 ![θ])
          (by simpa [K_c2, K_c1, Fin.snoc_castSucc, Fin.snoc_last] using hθ_mem) (hEq.symm.trans hcF_eq.symm)
      · have hq_eq : q = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), Real.sin θ]) := by
          ext i; fin_cases i <;> simp [parabSheetG, hq.1, hq.2.1, hsin_θ, htop]
        have hcG_eq : curve2 (Fin.last (C + 1)) (WithLp.toLp 2 ![θ]) = Φ_col q := by
          simp only [curve2, Fin.snoc_last]; rw [hq_eq]; rfl
        exact hg_curve2 (Fin.last (C + 1)) u (mem_closedBall_zero_iff.mpr hu1) (WithLp.toLp 2 ![θ])
          (by simpa [K_c2, Fin.snoc_last] using hθ_mem) (hEq.symm.trans hcG_eq.symm)
    · have huA : u ∈ A_col1 := ⟨(not_le.mp hu1).le, mem_closedBall_zero_iff.mp hu⟩
      have hmem_th : g u ∈ Metric.thickening ε_bdry (D_sm '' A_col1) :=
        Metric.mem_thickening_iff.mpr ⟨D_sm u, ⟨u, huA, rfl⟩,
          lt_of_lt_of_le (hg_cl u hu) (min_le_left _ _)⟩
      exact hεbdry_sub hmem_th ⟨q, hq, hEq⟩
  refine ⟨g, V', hV'_open, hD2V', hg_sm.mono Set.inter_subset_left, ?_, hg_disj_all, hg_small,
    hg_imm, hg_self, hg_fin, hg_dp_open, hg_surf, hg_pts, ?_, ?_⟩
  · intro u hu hu_ge
    rw [hg_fix u hu_ge]
    exact hDsm_eq_col u (by linarith) (mem_ball_zero_iff.mp hu.2).le
  · intro c x hx t ht
    simpa [K_c2, K_c1, curve2, curve1, Fin.snoc_castSucc] using
      hg_curve2 c.castSucc.castSucc x hx t (by simpa [K_c2, K_c1, Fin.snoc_castSucc] using ht)
  · intro u hu
    have htri : dist (g u) (D_raw u) < δ_c0 := by
      have h1 := lt_of_lt_of_le (hg_cl u hu) (min_le_right _ _)
      have h2 := hDsm_close u hu
      linarith [dist_triangle (g u) (D_sm u) (D_raw u)]
    constructor
    · intro hle
      have hEq : D_raw u = D_in ⟨(1 / r_cut) • u, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr_cut_pos),
            one_div_mul_eq_div]
          exact (div_le_one hr_cut_pos).mpr hle⟩ := by
        dsimp only [D_raw]; rw [ite_eq_left hle]
        change D_in (clampIn u) = _
        congr 1; apply Subtype.ext; change (1 / max r_cut ‖u‖) • u = (1 / r_cut) • u
        rw [max_eq_left hle]
      simpa only [r_cut, hEq] using htri
    · intro hge
      have hsq_u : squash u = u := by
        dsimp only [squash]; rw [ite_eq_left (by linarith [mem_closedBall_zero_iff.mp hu])]
      have hEq : D_raw u = Φ_col (embL u) := by
        dsimp only [D_raw]
        by_cases hle : ‖u‖ ≤ r_cut
        · rw [ite_eq_left hle, hDraw_agree u (le_antisymm hle hge), hsq_u]
        · rw [ite_eq_right hle, hsq_u]
      simpa only [embL, hEq] using htri

end C0CloseHelpers

#print axioms v6attack_lensInnerMap_dist_close3LensFillParam
#print axioms v6attack_glue_disc_and_boundary_homotopy_thin
#print axioms v6attack_collarTwistMap_core_dist_le_all
#print axioms v6attack_close3_inner_generic_immersed_disc_of_fill_c0

end Poincare4DModern.Core
