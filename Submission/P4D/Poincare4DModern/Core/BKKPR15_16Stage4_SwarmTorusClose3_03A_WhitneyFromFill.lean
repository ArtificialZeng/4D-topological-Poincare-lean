import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyDiscGlue4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2FillTransfer4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Close3 Module 03A — Framed Immersed Whitney Disc From Explicit Continuous Filling
(`BKKPR15_16Stage4_SwarmTorusClose3_03A_WhitneyFromFill`)

Adapts `exists_inner_generic_immersed_disc_on_collar_4d` and `exists_framed_whitney_disc_on_collar_4d`
to build a literal `FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col` from an **explicit**
continuous filling disc `D_bdry : C(ClosedD2, M)` in `M \ K_fill` (such as the controlled fillings
in `M \ bodyObstacle_v4` provided by `SwarmFilledPairing`, where `M \ bodyObstacle_v4` is NOT
1-connected because of the codimension-2 tori `Σ_m`!).

Main exported theorems:
- `close3ParabLensBdryParam`: continuous parameterization `BoundaryS1 → parabLensBdry2D`.
- `exists_close3_framed_whitney_disc_of_cut_fill`: builds `FramedWhitneyDiscOnCollar4D` from an
  explicit continuous filling of the inner cut circle `γ_cut`.
- `exists_close3_framed_whitney_disc_of_bdry_fill`: glues any explicit continuous filling `D_bdry`
  of `Φ_col ∘ close3ParabLensBdryParam` across the linear collar homotopy inside
  `Metric.thickening ρ_c parabLensBdry4D` and emits a literal `FramedWhitneyDiscOnCollar4D`!
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace
open Set Filter Topology
open Poincare4DModern.DiffTop Poincare4DModern.Outer

namespace Poincare4DModern.Core

section Close3WhitneyFromFill

private lemma contDiffAt_chart_comp_of_contMDiffAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {k : ℕ} {f : Euc k → M} {z : Euc k}
    (hf : ContMDiffAt (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc4)) ∞ f z) :
    ContDiffAt ℝ ∞ (chartAt Euc4 (f z) ∘ f) z := by
  have h := (contMDiffAt_iff.mp hf).2
  simpa [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
    contDiffWithinAt_univ] using h


set_option maxHeartbeats 1200000 in
lemma exists_close3_inner_generic_immersed_disc_of_fill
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
    (hDin_small_M : HasControlDiameter r δ_fill (Set.range D_in)) :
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
      (∀ (c : Fin C), ∀ x ∈ Metric.closedBall (0 : Euc 2) (1 - ε ^ 2 / 4), ∀ t ∈ K_c c, g x ≠ curve c t) := by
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
  -- Check `embL u ∈ Metric.thickening (ρ_c / 2) parabLensBdry4D` on the annulus `1 - ε² ≤ ‖u‖ ≤ 1 + ε²/4`!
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
  -- Extend `embL` slightly past `‖u‖ = 1` into `Metric.thickening ρ_c parabLensBdry4D` via compactness!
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
  -- Step A: Fill the inner loop `γ_cut : BoundaryS1 → M \ K_fill` at radius `r_cut = 1 - ε²/2`!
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
  have hγ_small : HasControlDiameter (fun x : {y : M // y ∉ K_fill} => r x.1) δ_loop (Set.range γ_cut) := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    have hm : ∀ z : BoundaryS1, Φ_col (embL (r_cut • z.1)) ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D := fun z => by
      have hn : ‖r_cut • (z.1 : Euc 2)‖ = r_cut := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_cut_pos, mem_sphere_zero_iff_norm.mp z.2, mul_one]
      exact ⟨embL (r_cut • z.1), Metric.thickening_mono (by linarith) _
        (hembL_thick_unit _ (by rw [hn]; dsimp [r_cut]; linarith) (by rw [hn]; exact hr_cut_lt1.le)), rfl⟩
    exact hΦ_small _ (hm z₁) _ (hm z₂)
  let D_in_sub : C(ClosedD2, {y : M // y ∉ K_fill}) :=
    ⟨fun w => ⟨D_in w, fun hK => Set.disjoint_left.mp hDin_disj_K ⟨w, rfl⟩ hK⟩,
      D_in.continuous.subtype_mk _⟩
  have hDin_bdy : ∀ z : BoundaryS1, D_in_sub (boundaryS1ToD2 z) = γ_cut z := fun z =>
    Subtype.ext (hDin_bdy_M z)
  have hDin_small : HasControlDiameter (fun x : {y : M // y ∉ K_fill} => r x.1) δ_fill (Set.range D_in_sub) := by
    rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩
    exact hDin_small_M (D_in w₁) ⟨w₁, rfl⟩ (D_in w₂) ⟨w₂, rfl⟩
  let D_in := D_in_sub
  -- Step B: Glue `D_in` (on `‖u‖ ≤ r_cut`) with `Φ_col ∘ embL` (on `r_cut ≤ ‖u‖ ≤ 1 + δ_ext`, clamped radially)!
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
    if ‖u‖ ≤ r_cut then (D_in (clampIn u)).1 else Φ_col (embL (squash u))
  have hDraw_agree : ∀ u : Euc 2, ‖u‖ = r_cut → (D_in (clampIn u)).1 = Φ_col (embL (squash u)) := fun u hu => by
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
      (continuous_subtype_val.comp (D_in.continuous.comp hclamp_cont)).continuousOn.congr fun u hu => by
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
    · exact (D_in (clampIn u)).2 hxK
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
  -- 2-hop control diameter of `D_raw '' closedBall 0 1`: `D_in` (`< δ_fill`) + collar (`< δ_loop ≤ δ_fill`) meeting at `u₀`!
  have hDraw_small : HasControlDiameter r δ_1 (D_raw '' Metric.closedBall (0 : Euc 2) 1) := by
    let p_anchor : M := Φ_col (embL (WithLp.toLp 2 ![r_cut, (0 : ℝ)]))
    have hu0_norm : ‖(WithLp.toLp 2 ![r_cut, (0 : ℝ)] : Euc 2)‖ = r_cut := by
      have hsq : ‖(WithLp.toLp 2 ![r_cut, (0 : ℝ)] : Euc 2)‖ ^ 2 = r_cut ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![r_cut, (0 : ℝ)] : Euc 2), hr_cut_pos]
    have hpa_in : p_anchor ∈ Set.range (fun z : ClosedD2 => (D_in z).1) := by
      refine ⟨clampIn (WithLp.toLp 2 ![r_cut, (0 : ℝ)]), ?_⟩
      have hsq_u : squash (WithLp.toLp 2 ![r_cut, (0 : ℝ)]) = WithLp.toLp 2 ![r_cut, (0 : ℝ)] := by
        dsimp only [squash]; rw [ite_eq_left (by rw [hu0_norm]; linarith)]
      change (D_in (clampIn (WithLp.toLp 2 ![r_cut, (0 : ℝ)]))).1 = p_anchor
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
        · rw [← hza]; exact hDin_small (D_in (clampIn u)) ⟨clampIn u, rfl⟩ (D_in za) ⟨za, rfl⟩
        · rw [← hza]; exact hDin_small (D_in za) ⟨za, rfl⟩ (D_in (clampIn u)) ⟨clampIn u, rfl⟩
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
  -- Step C: Smooth-approximate `D_raw` rel `A_sm := {1 - 3 * ε²/8 ≤ ‖u‖ ≤ 1 + δ_ext/2}` inside `V₀ := {r_cut < ‖u‖ < 1 + δ_ext}`!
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
  obtain ⟨D_sm, V, hV_open, hD2V, hV0V, _, hDsm_sm, hDsm_fix, hDsm_disjK, hDsm_small, _⟩ :=
    exists_smooth_disc_approx_controlled_4d hr hK_fill hDraw_cont hDraw_disjK hDraw_small
      hAsm_cl hV₀_open hAsm_sub hDraw_V0 zero_lt_one
  -- Step D: Verify `D_sm` is a smooth embedding on the collar `{1 - ε²/4 ≤ ‖u‖ ≤ 1}` and perturb via `exists_rel_generic_immersion_2_4`!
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
      (contDiffAt_chart_comp_of_contMDiffAt (hΦ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hmem_th))).differentiableAt (by simp)
    have hchain : fderiv ℝ (chartAt Euc4 (Φ_col (embL u)) ∘ Φ_col ∘ embL) u =
        (fderiv ℝ (chartAt Euc4 (Φ_col (embL u)) ∘ Φ_col) (embL u)).comp (fderiv ℝ embL u) :=
      (hd_Φ.hasFDerivAt.comp u hd_emb.hasFDerivAt).fderiv
    have hemb_inj : Function.Injective (fderiv ℝ embL u) := by
      have hL_bij := lensInnerMap_bijective_fderiv hε0 (by linarith) hdom_u.1 hdom_u.2
      -- Coordinate `(1, 2)` of `embL` IS `lensInnerMap ε`!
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
  -- Append the two boundary curves `parabSheetF (sin t, 0)` and `parabSheetG (0, sin t)` on `[-π/2, π/2]`!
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
  -- Uniform positive distance between compact `D_sm '' {r₁ ≤ ‖u‖ ≤ 1}` and compact `Φ_col '' parabLensBdry4D`!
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
  -- Invoke `exists_rel_generic_immersion_2_4` with `C^0` margin `ε_bdry`!
  obtain ⟨g, hg_sm, hg_fix, hg_cl, hg_disjK, hg_small, hg_imm, hg_self, hg_fin, hg_dp_open,
    hg_surf, hg_pts, hg_curve2⟩ :=
    exists_rel_generic_immersion_2_4 hr hK_fill hr₁_pos hr₁₂ hr₂_lt1 hV_open hD2V hDsm_sm
      hDsm_disjK hDsm_small hDsm_col_imm hDsm_col_inj hsurf_sm hP_fin hKc2_cpt hcurve2_sm hεbdry_pos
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
        Metric.mem_thickening_iff.mpr ⟨D_sm u, ⟨u, huA, rfl⟩, hg_cl u hu⟩
      exact hεbdry_sub hmem_th ⟨q, hq, hEq⟩
  refine ⟨g, V', hV'_open, hD2V', hg_sm.mono Set.inter_subset_left, ?_, hg_disj_all, hg_small,
    hg_imm, hg_self, hg_fin, hg_dp_open, hg_surf, hg_pts, ?_⟩
  · intro u hu hu_ge
    rw [hg_fix u hu_ge]
    exact hDsm_eq_col u (by linarith) (mem_ball_zero_iff.mp hu.2).le
  · intro c x hx t ht
    simpa [K_c2, K_c1, curve2, curve1, Fin.snoc_castSucc] using
      hg_curve2 c.castSucc.castSucc x hx t (by simpa [K_c2, K_c1, Fin.snoc_castSucc] using ht)


private lemma euc2_core_to_euc4_contDiff :
    ContDiff ℝ ∞ (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) := by
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 => fun k : Fin 4 => (![(0 : ℝ), p 0, p 1, 0] : Fin 4 → ℝ) k) := by
    rw [contDiff_pi]; intro k; fin_cases k
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact contDiff_const
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma euc4_to_lens2D_contDiff :
    ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![z 1, z 2] : Euc 2)) := by
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun k : Fin 2 => (![z 1, z 2] : Fin 2 → ℝ) k) := by
    rw [contDiff_pi]; intro k; fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma euc4_to_norm2D_contDiff :
    ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![z 0, z 3] : Euc 2)) := by
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun k : Fin 2 => (![z 0, z 3] : Fin 2 → ℝ) k) := by
    rw [contDiff_pi]; intro k; fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma euc2ProdToEuc4_contDiff' : ContDiff ℝ ∞ euc2ProdToEuc4 := by
  have hpi : ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 => fun k : Fin 4 => (![q.1 0, q.1 1, q.2 0, q.2 1] : Fin 4 → ℝ) k) := by
    rw [contDiff_pi]; intro k; fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

/-- Cover any compact subset `K ⊆ U_2d` (open in `Euc 2`) by finitely many global `ContMDiff ∞`
maps `s_k : Euc 2 → M` agreeing on `closedBall 0 1` with `w ↦ Φ_col (0, c_k + r_k • w, 0)`. -/
private lemma exists_smooth_cover_collar_annulus_2d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    {K : Set (Euc 2)} (hK_cpt : IsCompact K)
    (hK_sub : ∀ p ∈ K, (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D) :
    ∃ (N : ℕ) (c : Fin N → Euc 2) (rad : Fin N → ℝ) (s : Fin N → Euc 2 → M),
      (∀ k, 0 < rad k) ∧
      (∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (s k)) ∧
      (∀ k, ∀ w ∈ Metric.closedBall (0 : Euc 2) 1,
        s k w = Φ_col (WithLp.toLp 2 ![(0 : ℝ), (c k + rad k • w) 0, (c k + rad k • w) 1, 0])) ∧
      K ⊆ ⋃ k : Fin N, Metric.ball (c k) (rad k) := by
  classical
  let U2 : Set (Euc 2) := (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) ⁻¹'
    Metric.thickening ρ_c parabLensBdry4D
  have hU2_open : IsOpen U2 := Metric.isOpen_thickening.preimage euc2_core_to_euc4_contDiff.continuous
  have hpt : ∀ p ∈ K, ∃ r > 0, Metric.ball p (2 * r) ⊆ U2 := fun p hp => by
    obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp hU2_open p (hK_sub p hp)
    exact ⟨δ / 2, half_pos hδ0, by simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hδsub⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK_cpt.elim_finite_subcover_image
    (c := fun p : Euc 2 => if h : p ∈ K then Metric.ball p (hpt p h).choose else ∅)
    (fun p hp => by rw [dite_eq_left hp]; exact Metric.isOpen_ball)
    (fun p hp => mem_iUnion₂.mpr ⟨p, hp, by rw [dite_eq_left hp]; exact Metric.mem_ball_self (hpt p hp).choose_spec.1⟩)
  let tf : Finset (Euc 2) := ht_fin.toFinset
  let N := tf.card
  let e : Fin N ≃ tf := (Fintype.equivFinOfCardEq (Fintype.card_coe tf)).symm
  let c : Fin N → Euc 2 := fun k => (e k).1
  have hc_K : ∀ k : Fin N, c k ∈ K := fun k => ht_sub (ht_fin.mem_toFinset.mp (e k).2)
  let rad : Fin N → ℝ := fun k => (hpt (c k) (hc_K k)).choose
  have hrad_pos : ∀ k, 0 < rad k := fun k => (hpt (c k) (hc_K k)).choose_spec.1
  have hrad_sub : ∀ k, Metric.ball (c k) (2 * rad k) ⊆ U2 := fun k => (hpt (c k) (hc_K k)).choose_spec.2
  let s : Fin N → Euc 2 → M := fun k w =>
    Φ_col (WithLp.toLp 2 ![(0 : ℝ), (c k + rad k • smoothClamp2DUnit w) 0, (c k + rad k • smoothClamp2DUnit w) 1, 0])
  refine ⟨N, c, rad, s, hrad_pos, fun k => ?_, fun k w hw => ?_, ?_⟩
  · have haff : ContDiff ℝ ∞ (fun w : Euc 2 => c k + rad k • smoothClamp2DUnit w) :=
      contDiff_const.add (smoothClamp2DUnit_contDiff.const_smul (rad k))
    have h4 : ContDiff ℝ ∞ (fun w : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ),
        (c k + rad k • smoothClamp2DUnit w) 0, (c k + rad k • smoothClamp2DUnit w) 1, 0] : Euc4)) :=
      euc2_core_to_euc4_contDiff.comp haff
    refine hΦ_sm.comp_contMDiff h4.contMDiff fun w => hrad_sub k ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hrad_pos k)]
    have hlt := smoothClamp2DUnit_norm_lt_two w
    nlinarith [hrad_pos k]
  · dsimp only [s]; rw [smoothClamp2DUnit_eq_self (mem_closedBall_zero_iff.mp hw)]
  · intro p hp
    rcases mem_iUnion₂.mp (ht_cov hp) with ⟨q, hqt, hpq⟩
    rw [dite_eq_left (ht_sub hqt)] at hpq
    exact mem_iUnion.mpr ⟨e.symm ⟨q, ht_fin.mem_toFinset.mpr hqt⟩, by simpa [c, rad] using hpq⟩

private lemma collarTwistMap_core_dist_le (m : ℤ) {lam_box s y : ℝ} (hlam0 : 0 < lam_box)
    (hy0 : 0 < y) (hy_top : y ≤ 1 - s ^ 2) (h34 : 1 - s ^ 2 - y ≤ 34 * lam_box) :
    dist (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), s, y, 0]))
      (WithLp.toLp 2 ![(0 : ℝ), s, y, 0]) ≤ 81 * lam_box := by
  have hcl := multiBdyTwist4D_core_close m hlam0 s (1 - s ^ 2 - y)
    (by linarith only [hy_top]) (by linarith only [h34, hlam0])
  unfold collarTwistMap; rw [ite_eq_left (by simpa using hy0)]
  have harg : (WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 1,
      1 - (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 1 ^ 2 - (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 2,
      (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 0, (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 3] : Euc4) =
      WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0] := by ext i; fin_cases i <;> simp
  rw [harg, dist_eq_norm]
  set w := multiBdyTwist4D m lam_box (WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0])
  have hw0 : w 0 = s := by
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
        have hloc_eq : (WithLp.toLp 2 ![((WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0] : Euc4) 0 - c_r) / w_x,
            (WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0] : Euc4) 1 / lam_box,
            (WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0] : Euc4) 2 / lam_box,
            (WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0] : Euc4) 3 / lam_box] : Euc4) =
            WithLp.toLp 2 ![(s - c_r) / w_x, (1 - s ^ 2 - y) / lam_box, (0 : ℝ), 0] := by ext i; fin_cases i <;> simp
        have hpre : bdyTwistPreRot (if 0 ≤ m then 1 else -1)
            (WithLp.toLp 2 ![(s - c_r) / w_x, (1 - s ^ 2 - y) / lam_box, (0 : ℝ), 0]) =
            WithLp.toLp 2 ![(s - c_r) / w_x, (1 - s ^ 2 - y) / lam_box, 0, 0] := by
          ext i; fin_cases i <;> simp [bdyTwistPreRot]
        have hcm0 : (bdyTwistCollarMap (if 0 ≤ m then 1 else -1) 1
            (WithLp.toLp 2 ![(s - c_r) / w_x, (1 - s ^ 2 - y) / lam_box, (0 : ℝ), 0])) 0 = (s - c_r) / w_x := by
          rw [bdyTwistCollarMap, hpre]; rfl
        change c_r + w_x * (bdyTwistCollarMap (if 0 ≤ m then 1 else -1) 1 _) 0 = s
        rw [hloc_eq, hcm0, mul_div_cancel₀ _ hw_ne]; ring
  have hnorm_eq : ‖topBoxToParab w - WithLp.toLp 2 ![(0 : ℝ), s, y, 0]‖ =
      ‖w - WithLp.toLp 2 ![s, (0 : ℝ), 1 - s ^ 2 - y, 0]‖ := by
    have hsq : ‖topBoxToParab w - WithLp.toLp 2 ![(0 : ℝ), s, y, 0]‖ ^ 2 =
        ‖w - WithLp.toLp 2 ![s, (0 : ℝ), 1 - s ^ 2 - y, 0]‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [PiLp.sub_apply, topBoxToParab, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Real.norm_eq_abs, sq_abs, hw0]
      ring
    nlinarith only [hsq, norm_nonneg (topBoxToParab w - WithLp.toLp 2 ![(0 : ℝ), s, y, 0]),
      norm_nonneg (w - WithLp.toLp 2 ![s, (0 : ℝ), 1 - s ^ 2 - y, 0])]
  rw [hnorm_eq]; exact hcl


set_option maxHeartbeats 1600000 in
theorem exists_close3_framed_whitney_disc_of_cut_fill
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    {δ_loop δ_fill δ_1 δ_W : ControlRadius}
    (hδ_loop_le : ∀ t, δ_loop t ≤ δ_fill t)
    (hδ_chain1 : ∀ t, δ_fill t ≤ chainControlRadius δ_1 2 (by omega) t)
    (hδ_chain2 : ∀ t, δ_1 t ≤ chainControlRadius δ_W 2 (by omega) t)
    {K_fill : Set M} (hK_fill : IsClosed K_fill)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_small : HasControlDiameter r δ_loop (Φ_col '' Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_fill)
    {B : ℕ} {surf : Fin B → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C : ℕ} {K_c : Fin C → Set (Euc 1)} {curve : Fin C → Euc 1 → M}
    (hKc_cpt : ∀ c, IsCompact (K_c c))
    (hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c))
    (D_in : C(ClosedD2, M))
    (hDin_bdy : ∀ z : BoundaryS1,
      let ε : ℝ := min (ρ_c / 64) (1 / 32)
      D_in (boundaryS1ToD2 z) =
        Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε ((1 - ε ^ 2 / 2) • (z.1 : Euc 2)) 0,
          lensInnerMap ε ((1 - ε ^ 2 / 2) • (z.1 : Euc 2)) 1, 0]))
    (hDin_disj_K : Disjoint (Set.range D_in) K_fill)
    (hDin_small : HasControlDiameter r δ_fill (Set.range D_in)) :
    ∃ W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col,
      (∀ (j : Fin B), ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (surf j) p y) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4), W.wCore p ∉ P_pts) ∧
      (∀ (c : Fin C), ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ t ∈ K_c c, W.wCore p ≠ curve c t) := by
  classical
  let ε : ℝ := min (ρ_c / 64) (1 / 32)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_rho : ε ≤ ρ_c / 64 := min_le_left _ _
  have hε_32 : ε ≤ 1 / 32 := min_le_right _ _
  have hε1 : ε < 1 / 8 := by linarith only [hε_32]
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε_sq_small : ε ^ 2 < 1 / 100 := by nlinarith only [hε0, hε_32]
  -- Cover the compact outer lens annulus `K_col := parabLens2D \ lensInnerMap ε '' ball 0 (1 - ε^2 / 8)`
  -- by finitely many smooth 2D charts `s_col` so `g '' closedBall 0 (1 - ε^2/4)` is transverse to the collar!
  have hdom_ball : ∀ u : Euc 2, ‖u‖ < 1 + ε ^ 2 / 4 → u 0 ^ 2 < 1 + ε ^ 2 ∧ ((1 - ε) * u 0) ^ 2 < 1 := fun u hu => by
    have hu0 : |u 0| < 1 + ε ^ 2 / 4 :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2) : |u 0| ≤ ‖u‖) hu
    constructor
    · rw [← sq_abs (u 0)]; nlinarith only [abs_nonneg (u 0), hu0, hε_sq_small, hε_sq_pos]
    · have h1 : |(1 - ε) * u 0| < 1 := by
        rw [abs_mul, abs_of_pos (by linarith only [hε_32] : 0 < 1 - ε)]
        nlinarith only [hε0, hε_32, hu0, abs_nonneg (u 0), hε_sq_small]
      rw [← sq_abs]; nlinarith only [abs_nonneg ((1 - ε) * u 0), h1]
  have hlens_open_img : ∀ r_rad : ℝ, 0 < r_rad → r_rad ≤ 1 →
      IsOpen (lensInnerMap ε '' Metric.ball (0 : Euc 2) r_rad) := fun r_rad hr0 hr1 => by
    let S2 : Set (Euc 2) := {p : Euc 2 | p 0 ^ 2 < 1 ∧ (p 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2}
    have hS2_open : IsOpen S2 :=
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const).inter
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.div_const (1 - ε)).pow 2) continuous_const)
    have hEq : lensInnerMap ε '' Metric.ball (0 : Euc 2) r_rad =
        S2 ∩ lensInnerMapInv ε ⁻¹' Metric.ball (0 : Euc 2) r_rad := by
      ext p; constructor
      · rintro ⟨u, hu, rfl⟩
        have hdom := hdom_ball u (by have := mem_ball_zero_iff.mp hu; linarith only [this, hr1, hε_sq_pos])
        refine ⟨⟨hdom.2, ?_⟩, ?_⟩
        · change ((1 - ε) * u 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2
          rw [mul_div_cancel_left₀ (u 0) (by linarith only [hε_32] : (1 - ε) ≠ 0)]; exact hdom.1
        · rw [Set.mem_preimage, lensInnerMapInv_lensInnerMap hε0 (by linarith only [hε1]) hdom.1 hdom.2]; exact hu
      · rintro ⟨hpS2, hinv⟩
        refine ⟨lensInnerMapInv ε p, hinv, lensInnerMap_lensInnerMapInv hε0 (by linarith only [hε1]) hpS2.1 hpS2.2⟩
    rw [hEq]
    exact (lensInnerMapInv_contDiffOn hε0 (by linarith only [hε1])).continuousOn.isOpen_inter_preimage
      hS2_open Metric.isOpen_ball
  let K_col : Set (Euc 2) := parabLens2D \ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2 / 8)
  have hKcol_cpt : IsCompact K_col :=
    isCompact_parabLens2D.diff (hlens_open_img (1 - ε ^ 2 / 8) (by linarith only [hε_sq_small]) (by linarith only [hε_sq_pos]))
  have hKcol_sub : ∀ p ∈ K_col, (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D := by
    intro p hp
    have hout : p ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := fun h =>
      hp.2 (Set.image_mono (Metric.ball_subset_ball (by linarith only [hε_sq_pos])) h)
    obtain ⟨q, hq, hpq⟩ := lensInnerMap_compl_close_bdry hε0 hε1 hp.1 hout
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0], ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩
    have hdist : dist (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) = dist p q := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) - WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]‖ ^ 2 = ‖p - q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]; simp
      nlinarith only [hsq, norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) - WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]), norm_nonneg (p - q)]
    rw [hdist]; linarith only [hpq, hε_rho, hρc0]
  obtain ⟨N_col, c_col, rad_col, s_col, hradcol_pos, hscol_sm, hscol_eq, hKcol_cov⟩ :=
    exists_smooth_cover_collar_annulus_2d hΦ_sm hKcol_cpt hKcol_sub
  -- Combine `surf` and `s_col` into one `Fin (B + N_col)` family for Step 4.1!
  let surfAll : Fin (B + N_col) → Euc 2 → M := Fin.append surf s_col
  have hsurfAll_sm : ∀ j : Fin (B + N_col), ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surfAll j) := fun j =>
    Fin.addCases (fun i => by simpa [surfAll] using hsurf_sm i)
      (fun k => by simpa [surfAll] using hscol_sm k) j
  -- Step 4.1: Build generic inner immersed disc `g₀` and refine via `exists_rel_generic_immersion_2_4`
  -- on `r₁ ∈ (1 - ε²/4, 1 - ε²/8)` so `g` stays disjoint from `Φ_col '' K_outer` across the `[r₁, 1 - ε²/8]` band!
  have hΦ_int_disj : Disjoint (Φ_col '' (parabLensInt4D ∩ Metric.thickening ρ_c parabLensBdry4D)) K_fill :=
    hΦ_disj_K.mono_left (Set.image_mono Set.inter_subset_right)
  obtain ⟨g₀, V, hV_open, hD2V, hg0_sm, hg0_col, hg0_disj, hg0_small, hg0_imm, _, hg0_fin_dp, _,
      _, _, _⟩ :=
    exists_close3_inner_generic_immersed_disc_of_fill hr hδ_loop_le hδ_chain1 hK_fill hρc0 hρc1
      hΦ_sm hΦ_inj hΦ_bij hΦ_small hΦ_int_disj hε0 le_rfl hsurfAll_sm hP_fin hKc_cpt hcurve_sm
      D_in hDin_bdy hDin_disj_K hDin_small
  let K_outer : Set (Euc 2) := parabLens2D \ lensInnerMap ε '' Metric.ball (0 : Euc 2) 1
  have hKouter_cpt : IsCompact K_outer :=
    isCompact_parabLens2D.diff (hlens_open_img 1 zero_lt_one le_rfl)
  have hKouter_sub_Kcol : K_outer ⊆ K_col := fun p hp =>
    ⟨hp.1, fun h => hp.2 (Set.image_mono (Metric.ball_subset_ball (by linarith only [hε_sq_pos])) h)⟩
  let K_out_M : Set M := (fun p : Euc 2 => Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) '' K_outer
  have hKoutM_cpt : IsCompact K_out_M :=
    hKouter_cpt.image_of_continuousOn
      ((hΦ_sm.continuousOn.comp euc2_core_to_euc4_contDiff.continuous.continuousOn
        fun p hp => hKcol_sub p (hKouter_sub_Kcol hp)))
  have hS8_disj : Metric.sphere (0 : Euc 2) (1 - ε ^ 2 / 8) ⊆ V ∩ g₀ ⁻¹' K_out_Mᶜ := by
    intro u hu
    have hu_n : ‖u‖ = 1 - ε ^ 2 / 8 := mem_sphere_zero_iff_norm.mp hu
    have hu_D1 : u ∈ Metric.closedBall (0 : Euc 2) 1 :=
      mem_closedBall_zero_iff.mpr (by linarith only [hu_n, hε_sq_pos])
    refine ⟨hD2V hu_D1, ?_⟩
    rintro ⟨q, hq, hEq⟩
    have hg0_u : g₀ u = Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0]) :=
      hg0_col u (hD2V hu_D1) hu_n.ge
    have hu_Kcol : lensInnerMap ε u ∈ K_col := by
      have hl := lensInnerMap_mem_intLens hε0 (by linarith only [hε1]) hu_D1
      refine ⟨⟨hl.1.le, hl.2.1.le, hl.2.2.le⟩, ?_⟩
      rintro ⟨v, hv, hEqv⟩
      have hvu := lensInnerMap_injOn hε0 (by linarith only [hε1])
        (hdom_ball v (by have := mem_ball_zero_iff.mp hv; linarith only [this, hε_sq_pos]))
        (hdom_ball u (by linarith only [hu_n, hε_sq_pos])) hEqv
      rw [hvu] at hv; have := mem_ball_zero_iff.mp hv; linarith only [this, hu_n]
    have hq_eq : WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] =
        WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0] :=
      hΦ_inj (hKcol_sub q (hKouter_sub_Kcol hq)) (hKcol_sub _ hu_Kcol) (hEq.trans hg0_u)
    have hq_lens : lensInnerMap ε u = q := by
      ext i; fin_cases i
      · exact (congrArg (fun w : Euc4 => w 1) hq_eq).symm
      · exact (congrArg (fun w : Euc4 => w 2) hq_eq).symm
    exact hq.2 ⟨u, mem_ball_zero_iff.mpr (by linarith only [hu_n, hε_sq_pos]), hq_lens⟩
  have hV_pre_open : IsOpen (V ∩ g₀ ⁻¹' K_out_Mᶜ) :=
    hg0_sm.continuousOn.isOpen_inter_preimage hV_open hKoutM_cpt.isClosed.isOpen_compl
  obtain ⟨δ_sep, hδsep_pos, hδsep_sub⟩ :=
    (isCompact_sphere (0 : Euc 2) (1 - ε ^ 2 / 8)).exists_thickening_subset_open hV_pre_open hS8_disj
  let r_sep : ℝ := max (1 - ε ^ 2 / 4) (1 - ε ^ 2 / 8 - δ_sep / 2)
  have hrsep_lt : r_sep < 1 - ε ^ 2 / 8 := max_lt (by linarith only [hε_sq_pos]) (by linarith only [hδsep_pos])
  let S_dp : Finset ℝ := insert (1 - ε ^ 2 / 4) (hg0_fin_dp.toFinset.image fun p => min ‖p.1‖ ‖p.2‖)
  let M_dp : ℝ := S_dp.max' (Finset.insert_nonempty _ _)
  have hMdp_lt : M_dp < 1 - ε ^ 2 / 8 := by
    dsimp only [M_dp]; rw [Finset.max'_lt_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · linarith only [hε_sq_pos]
    · rcases Finset.mem_image.mp hv' with ⟨p, hp, rfl⟩
      have hp' := hg0_fin_dp.mem_toFinset.mp hp
      by_contra hge; push Not at hge
      have h1 : 1 - ε ^ 2 / 8 ≤ ‖p.1‖ := le_trans hge (min_le_left _ _)
      have h2 : 1 - ε ^ 2 / 8 ≤ ‖p.2‖ := le_trans hge (min_le_right _ _)
      have hKcol_of : ∀ w : Euc 2, 1 - ε ^ 2 / 8 ≤ ‖w‖ → ‖w‖ ≤ 1 → lensInnerMap ε w ∈ K_col := fun w hw1 hw2 => by
        have hl := lensInnerMap_mem_intLens hε0 (by linarith only [hε1]) (mem_closedBall_zero_iff.mpr hw2)
        refine ⟨⟨hl.1.le, hl.2.1.le, hl.2.2.le⟩, ?_⟩
        rintro ⟨v, hv, hEqv⟩
        have hvw := lensInnerMap_injOn hε0 (by linarith only [hε1])
          (hdom_ball v (by have := mem_ball_zero_iff.mp hv; linarith only [this, hε_sq_pos]))
          (hdom_ball w (by linarith only [hw2, hε_sq_pos])) hEqv
        rw [hvw] at hv; have := mem_ball_zero_iff.mp hv; linarith only [this, hw1]
      have heq_Φ : Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε p.1 0, lensInnerMap ε p.1 1, 0]) =
          Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε p.2 0, lensInnerMap ε p.2 1, 0]) := by
        rw [← hg0_col p.1 (hD2V hp'.1) h1, ← hg0_col p.2 (hD2V hp'.2.1) h2]; exact hp'.2.2.2
      have heq_4 := hΦ_inj (hKcol_sub _ (hKcol_of p.1 h1 (mem_closedBall_zero_iff.mp hp'.1)))
        (hKcol_sub _ (hKcol_of p.2 h2 (mem_closedBall_zero_iff.mp hp'.2.1))) heq_Φ
      have heq_l : lensInnerMap ε p.1 = lensInnerMap ε p.2 := by
        ext i; fin_cases i
        · exact congrArg (fun w : Euc4 => w 1) heq_4
        · exact congrArg (fun w : Euc4 => w 2) heq_4
      exact hp'.2.2.1 (lensInnerMap_injOn hε0 (by linarith only [hε1])
        (hdom_ball p.1 (by have := mem_closedBall_zero_iff.mp hp'.1; linarith only [this, hε_sq_pos]))
        (hdom_ball p.2 (by have := mem_closedBall_zero_iff.mp hp'.2.1; linarith only [this, hε_sq_pos])) heq_l)
  let r₁ : ℝ := (max r_sep M_dp + (1 - ε ^ 2 / 8)) / 2
  have hr1_gt_4 : 1 - ε ^ 2 / 4 < r₁ := by
    have : 1 - ε ^ 2 / 4 ≤ max r_sep M_dp := (le_max_left _ _).trans (le_max_left _ _)
    dsimp only [r₁]; linarith only [this, hε_sq_pos]
  have hr1_gt_pos : 0 < r₁ := by linarith only [hr1_gt_4, hε_sq_small]
  have hr1_lt_8 : r₁ < 1 - ε ^ 2 / 8 := by
    have : max r_sep M_dp < 1 - ε ^ 2 / 8 := max_lt hrsep_lt hMdp_lt
    dsimp only [r₁]; linarith only [this]
  have hr1_gt_sep : r_sep < r₁ := by
    have : r_sep ≤ max r_sep M_dp := le_max_left _ _
    dsimp only [r₁]; linarith only [this, hrsep_lt, hMdp_lt]
  have hr1_gt_Mdp : M_dp < r₁ := by
    have : M_dp ≤ max r_sep M_dp := le_max_right _ _
    dsimp only [r₁]; linarith only [this, hrsep_lt, hMdp_lt]
  have hg0_col_inj : Set.InjOn g₀ {x : Euc 2 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    intro x hx y hy hEq
    by_contra hxy
    have hmem : (x, y) ∈ hg0_fin_dp.toFinset :=
      hg0_fin_dp.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr hx.2, mem_closedBall_zero_iff.mpr hy.2, hxy, hEq⟩
    have hle : min ‖x‖ ‖y‖ ≤ M_dp :=
      Finset.le_max' S_dp _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), hmem, rfl⟩))
    have hge : r₁ ≤ min ‖x‖ ‖y‖ := le_min hx.1 hy.1
    linarith only [hle, hge, hr1_gt_Mdp]
  let A_band : Set (Euc 2) := {u : Euc 2 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ 1 - ε ^ 2 / 8}
  have hAband_cpt : IsCompact A_band :=
    (isCompact_closedBall (0 : Euc 2) (1 - ε ^ 2 / 8)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun u hu => mem_closedBall_zero_iff.mpr hu.2
  have hAband_sub_M : g₀ '' A_band ⊆ K_out_Mᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hr1_gt_pos hu.1
    let u_s : Euc 2 := ((1 - ε ^ 2 / 8) / ‖u‖) • u
    have hus_S8 : u_s ∈ Metric.sphere (0 : Euc 2) (1 - ε ^ 2 / 8) := by
      rw [mem_sphere_zero_iff_norm]; dsimp only [u_s]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith only [hε_sq_small]) hu_pos),
        div_mul_cancel₀ _ hu_pos.ne']
    have hdu : dist u u_s < δ_sep := by
      rw [dist_eq_norm]
      have hsub : u - u_s = (1 - (1 - ε ^ 2 / 8) / ‖u‖) • u := by
        dsimp only [u_s]; rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
        rw [sub_nonpos, one_le_div hu_pos]; exact hu.2)]
      have hmul : -((1 - (1 - ε ^ 2 / 8) / ‖u‖)) * ‖u‖ = (1 - ε ^ 2 / 8) - ‖u‖ := by
        field_simp [hu_pos.ne']; ring
      rw [hmul]
      have : 1 - ε ^ 2 / 8 - δ_sep / 2 ≤ r_sep := le_max_right _ _
      linarith only [hu.1, hr1_gt_sep, this, hδsep_pos]
    exact (hδsep_sub (Metric.mem_thickening_iff.mpr ⟨u_s, hus_S8, hdu⟩)).2
  have hAband_img_cpt : IsCompact (g₀ '' A_band) :=
    hAband_cpt.image_of_continuousOn (hg0_sm.continuousOn.mono fun u hu => hD2V (mem_closedBall_zero_iff.mpr (by linarith only [hu.2, hε_sq_pos])))
  obtain ⟨ε_pert, hεpert_pos, hεpert_sub⟩ :=
    hAband_img_cpt.exists_thickening_subset_open hKoutM_cpt.isClosed.isOpen_compl hAband_sub_M
  have hKbdry_closed : IsClosed (K_fill ∪ Φ_col '' parabLensBdry4D) :=
    hK_fill.union (isCompact_parabLensBdry4D.image_of_continuousOn
      (hΦ_sm.continuousOn.mono fun z hz => Metric.mem_thickening_iff.mpr ⟨z, hz, by simpa using hρc0⟩)).isClosed
  obtain ⟨g, hg_sm, hg_eq_g0, hg_close_g0, hg_disj, hg_small, hg_imm, hg_transv, hg_fin_dp, hg_dp_open,
      hg_surfAll, hg_P, hg_curve⟩ :=
    exists_rel_generic_immersion_2_4 hr hKbdry_closed hr1_gt_pos hr1_lt_8 (by linarith only [hε_sq_pos])
      hV_open hD2V hg0_sm hg0_disj hg0_small (fun x hx _ => hg0_imm x hx) hg0_col_inj
      hsurfAll_sm hP_fin hKc_cpt hcurve_sm hεpert_pos
  have hg_col : ∀ u ∈ V, 1 - ε ^ 2 / 8 ≤ ‖u‖ →
      g u = Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0]) := fun u huV hu8 => by
    rw [hg_eq_g0 u hu8]; exact hg0_col u huV hu8
  have hg_band_disj : ∀ u : Euc 2, r₁ ≤ ‖u‖ → ‖u‖ ≤ 1 - ε ^ 2 / 8 → g u ∉ K_out_M := fun u hu1 hu2 =>
    hεpert_sub (Metric.mem_thickening_iff.mpr ⟨g₀ u, ⟨u, ⟨hu1, hu2⟩, rfl⟩,
      hg_close_g0 u (mem_closedBall_zero_iff.mpr (by linarith only [hu2, hε_sq_pos]))⟩)
  -- Step 4.2: Build aligned normal framing `E_bl` and boundary-twist integer `m : ℤ`
  let r₀ : ℝ := 1 - ε ^ 2 / 32
  have hr0_gt : 3 / 4 < r₀ := by dsimp [r₀]; linarith only [hε_sq_small]
  obtain ⟨m, δ_b, η_f, E_bl, hδb_pos, hδb_eps, hηf_pos, hηf_le, hEbl_sm, hEbl_core, hEbl_bij,
      hEbl_outer, hEbl_disj, hEbl_small⟩ :=
    exists_aligned_framing_on_lens_4d hr hK_fill hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hε0 le_rfl
      hV_open hD2V hg_sm hg_col hg_disj hg_small hg_imm
  -- Step 4.3a: Choose `lam_box > 0` small enough so:
  -- (i) `lam_box < 1/1000`, `34 * lam_box < (3/4)*ε`, `81 * lam_box < ρ_c / 8`,
  -- (ii) `120 * lam_box < r_gap` where `g '' closedBall 0 1` is disjoint from `Φ_col '' thickening r_gap parabLensBdry4D`!
  have hg_cpt : IsCompact (g '' Metric.closedBall (0 : Euc 2) 1) :=
    (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn (hg_sm.continuousOn.mono hD2V)
  have hΦ_pre_open : IsOpen (Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' (g '' Metric.closedBall (0 : Euc 2) 1)ᶜ) :=
    hΦ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hg_cpt.isClosed.isOpen_compl
  have hbdry_sub_pre : parabLensBdry4D ⊆
      Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' (g '' Metric.closedBall (0 : Euc 2) 1)ᶜ := fun z hz =>
    ⟨Metric.mem_thickening_iff.mpr ⟨z, hz, by simpa using hρc0⟩,
     fun hmem => Set.disjoint_left.mp hg_disj hmem (Or.inr ⟨z, hz, rfl⟩)⟩
  obtain ⟨r_gap, hrgap_pos, hrgap_sub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hΦ_pre_open hbdry_sub_pre
  let lam_box : ℝ := min (min (1 / 2000 : ℝ) (ε / 64)) (min (ρ_c / 1024) (r_gap / 200))
  have hlam0 : 0 < lam_box := lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  have hlam1 : lam_box < 1 / 1000 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hlam_eps : 34 * lam_box < (3 / 4 : ℝ) * ε := by
    have : lam_box ≤ ε / 64 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [this, hε0]
  have hlam_rho : 81 * lam_box < ρ_c / 8 := by
    have : lam_box ≤ ρ_c / 1024 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [this, hρc0]
  have hlam_gap : 120 * lam_box < r_gap := by
    have : lam_box ≤ r_gap / 200 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [this, hrgap_pos]
  -- Step 4.3b: Choose `r_W > 0` around compact outer lens `K_out := parabLens4D \ inner` so
  -- `collarTwistMap m lam_box` is smooth, bijective `fderiv`, and maps into `thickening ρ_c parabLensBdry4D`!
  let U_in4 : Set Euc4 :=
    {z : Euc4 | (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) (r₀ + (3 / 2) * δ_b) ∧
      ‖(WithLp.toLp 2 ![z 0, z 3] : Euc 2)‖ < η_f}
  let U_ov4 : Set Euc4 :=
    {z : Euc4 | (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∈
      lensInnerMap ε '' {u : Euc 2 | r₀ + δ_b < ‖u‖ ∧ ‖u‖ < r₀ + 2 * δ_b} ∧
      ‖(WithLp.toLp 2 ![z 0, z 3] : Euc 2)‖ < η_f}
  let K_out4 : Set Euc4 :=
    parabLens4D \ {z : Euc4 | (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) (r₀ + (5 / 4) * δ_b)}
  have hKout4_cpt : IsCompact K_out4 :=
    isCompact_parabLens4D.diff
      ((hlens_open_img (r₀ + (5 / 4) * δ_b) (by linarith only [hr0_gt, hδb_pos])
        (by dsimp [r₀]; linarith only [hδb_eps, hε_sq_pos])).preimage euc4_to_lens2D_contDiff.continuous)
  let domCT : Set Euc4 :=
    Metric.thickening (ρ_c / 2) parabLensBdry4D ∩
      {p : Euc4 | 0 < p 2 → |p 1| ≤ 1 / 4 → -(lam_box / 8) < 1 - p 1 ^ 2 - p 2}
  have hdomCT_open : IsOpen domCT := by
    -- Equivalent open characterization: `p ∈ thickening (ρ_c/2) ∧ (p 2 < 0 ∨ 1/4 < |p 1| ∨ -(lam_box/8) < 1 - p 1^2 - p 2)`!
    have hEq : domCT = Metric.thickening (ρ_c / 2) parabLensBdry4D ∩
        ({p : Euc4 | p 2 < 0} ∪ {p : Euc4 | (1 / 4 : ℝ) < |p 1|} ∪
         {p : Euc4 | -(lam_box / 8) < 1 - p 1 ^ 2 - p 2}) := by
      ext p; constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
        by_cases hp2 : 0 < p 2
        · by_cases hp1 : |p 1| ≤ 1 / 4
          · exact Or.inr (h2 hp2 hp1)
          · exact Or.inl (Or.inr (not_le.mp hp1))
        · by_cases hp2' : p 2 < 0
          · exact Or.inl (Or.inl hp2')
          · have hp20 : p 2 = 0 := le_antisymm (not_lt.mp hp2) (not_lt.mp hp2')
            by_cases hp1 : |p 1| ≤ 1 / 4
            · right; change -(lam_box / 8) < 1 - p 1 ^ 2 - p 2; rw [hp20, sub_zero]
              have : p 1 ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith only [abs_nonneg (p 1), hp1]
              linarith only [this, hlam0]
            · exact Or.inl (Or.inr (not_le.mp hp1))
      · rintro ⟨h1, (h2 | h2) | h2⟩
        · exact ⟨h1, fun hp2 _ => absurd hp2 (not_lt.mpr h2.le)⟩
        · exact ⟨h1, fun _ hp1 => absurd hp1 (not_le.mpr h2)⟩
        · exact ⟨h1, fun _ _ => h2⟩
    rw [hEq]
    have hp1 : Continuous (fun p : Euc4 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    have hp2 : Continuous (fun p : Euc4 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    exact Metric.isOpen_thickening.inter
      (((isOpen_lt hp2 continuous_const).union (isOpen_lt continuous_const hp1.abs)).union
        (isOpen_lt continuous_const ((continuous_const.sub (hp1.pow 2)).sub hp2)))
  have hCT_sm : ContDiffOn ℝ ∞ (collarTwistMap m lam_box) domCT :=
    collarTwistMap_contDiffOn m hlam0 (by linarith only [hρc1])
  have hCT_det_cont : ContinuousOn (fun z : Euc4 => LinearMap.det (fderiv ℝ (collarTwistMap m lam_box) z).toLinearMap) domCT := by
    have hfd : ContinuousOn (fderiv ℝ (collarTwistMap m lam_box)) domCT :=
      hCT_sm.continuousOn_fderiv_of_isOpen hdomCT_open (by simp)
    have hentry : ∀ i j : Fin 4, ContinuousOn (fun z : Euc4 =>
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fderiv ℝ (collarTwistMap m lam_box) z).toLinearMap i j) domCT := fun i j => by
      have heval : ContinuousOn (fun z : Euc4 => (fderiv ℝ (collarTwistMap m lam_box) z) (EuclideanSpace.single j (1 : ℝ)) i) domCT :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn hfd)
      refine heval.congr fun z _ => ?_
      rw [LinearMap.toMatrix_apply]
      have hb : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j = EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [hb]; rfl
    have hdet_eq : ∀ z : Euc4, LinearMap.det (fderiv ℝ (collarTwistMap m lam_box) z).toLinearMap =
        Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fderiv ℝ (collarTwistMap m lam_box) z).toLinearMap) := fun z =>
      (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _).symm
    simp_rw [hdet_eq, Matrix.det_apply']
    exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => hentry (σ i) i)
  let W_out_good : Set Euc4 :=
    domCT ∩ collarTwistMap m lam_box ⁻¹' Metric.thickening ρ_c parabLensBdry4D ∩
      (domCT ∩ (fun z : Euc4 => LinearMap.det (fderiv ℝ (collarTwistMap m lam_box) z).toLinearMap) ⁻¹' {x : ℝ | x ≠ 0})
  have hWout_open : IsOpen W_out_good :=
    (hCT_sm.continuousOn.isOpen_inter_preimage hdomCT_open Metric.isOpen_thickening).inter
      (hCT_det_cont.isOpen_inter_preimage hdomCT_open isOpen_ne)
  have hKout_Wgood : K_out4 ⊆ W_out_good := by
    intro z hz
    have hzl : z ∈ parabLens4D := hz.1
    have hout_2d : (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := fun h =>
      hz.2 (Set.image_mono (Metric.ball_subset_ball (by dsimp [r₀]; linarith only [hε_sq_pos, hδb_pos])) h)
    have hz_th4 : z ∈ Metric.thickening (ρ_c / 4) parabLensBdry4D := by
      have hz_th := thickening_parabLens4D_compl_sub_bdry hε0 hε1 (by linarith only [hρc0] : 0 < ρ_c / 100)
        (Metric.mem_thickening_iff.mpr ⟨z, hzl, by simpa using (by linarith only [hρc0] : 0 < ρ_c / 100)⟩) hout_2d
      exact Metric.thickening_mono (by linarith only [hε_rho, hρc0] : 15 * ε + ρ_c / 100 ≤ ρ_c / 4) _ hz_th
    have hz_dom : z ∈ domCT :=
      ⟨Metric.thickening_mono (by linarith only [hρc0]) _ hz_th4,
       fun _ _ => by linarith only [hzl.2.2.2.2, hlam0]⟩
    have hz_eq : z = WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0] := by
      ext i; fin_cases i <;> simp [hzl.1, hzl.2.1]
    have hCT_in_rho : collarTwistMap m lam_box z ∈ Metric.thickening ρ_c parabLensBdry4D := by
      by_cases htop : 0 < z 2 ∧ |z 1| < 1 / 4 ∧ 1 - z 1 ^ 2 - z 2 ≤ 34 * lam_box
      · rcases htop with ⟨hz2, hz1, h34⟩
        have hd_ct : dist (collarTwistMap m lam_box z) z ≤ 81 * lam_box := by
          rw [hz_eq]; exact collarTwistMap_core_dist_le m hlam0 hz2 hzl.2.2.2.2 h34
        rcases Metric.mem_thickening_iff.mp hz_th4 with ⟨b, hb, hzb⟩
        exact Metric.mem_thickening_iff.mpr ⟨b, hb, lt_of_le_of_lt (dist_triangle _ z b) (by linarith only [hd_ct, hzb, hlam_rho, hρc0])⟩
      · have hfix : collarTwistMap m lam_box z = z := by
          by_cases hz2 : 0 < z 2
          · by_cases hz1 : |z 1| < 1 / 4
            · have hgt : 34 * lam_box < 1 - z 1 ^ 2 - z 2 := by
                by_contra hle; exact htop ⟨hz2, hz1, not_lt.mp hle⟩
              rw [collarTwistMap_eq_rotNormalMap m hlam0 hgt]
              unfold rotNormalMap; rw [ite_eq_left hz2]
              ext i; fin_cases i <;> simp [hzl.1, hzl.2.1]
            · exact collarTwistMap_eq_self_of_abs_ge m hlam0.ne' (not_lt.mp hz1)
          · unfold collarTwistMap; exact ite_eq_right hz2
        rw [hfix]; exact Metric.thickening_mono (by linarith only [hρc0]) _ hz_th4
    have hbij_z : Function.Bijective (fderiv ℝ (collarTwistMap m lam_box) z) := by
      rw [hz_eq]
      exact collarTwistMap_bijective_fderiv_core m hlam0 (ρ := ρ_c / 2) (by linarith only [hρc1, hρc0])
        (by rw [← hz_eq]; exact hz_dom.1) (fun _ _ => by linarith only [hzl.2.2.2.2, hlam0])
    exact ⟨⟨hz_dom, hCT_in_rho⟩, ⟨hz_dom, det_ne_zero_of_bijective4D hbij_z⟩⟩
  obtain ⟨r_out, hrout_pos, hrout_sub⟩ := hKout4_cpt.exists_thickening_subset_open hWout_open hKout_Wgood
  -- Also ensure `r_W` keeps `Metric.thickening r_W parabLens4D` strictly in `inner` OR in `thickening r_out K_out4`!
  have hK_mid_cpt : IsCompact (parabLens4D ∩ {z : Euc4 | (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∈
      lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (r₀ + (5 / 4) * δ_b)}) := by
    have hcl : IsClosed (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (r₀ + (5 / 4) * δ_b)) :=
      ((isCompact_closedBall (0 : Euc 2) (r₀ + (5 / 4) * δ_b)).image_of_continuousOn
        ((lensInnerMap_contDiffOn hε0).continuousOn.mono fun u hu =>
          (hdom_ball u (by have := mem_closedBall_zero_iff.mp hu; dsimp [r₀] at this; linarith only [this, hδb_eps, hε_sq_pos])).1)).isClosed
    exact isCompact_parabLens4D.inter_right (hcl.preimage euc4_to_lens2D_contDiff.continuous)
  have hUin4_open : IsOpen U_in4 :=
    ((hlens_open_img (r₀ + (3 / 2) * δ_b) (by linarith only [hr0_gt, hδb_pos])
      (by dsimp [r₀]; linarith only [hδb_eps, hε_sq_pos])).preimage euc4_to_lens2D_contDiff.continuous).inter
      (isOpen_lt euc4_to_norm2D_contDiff.continuous.norm continuous_const)
  have hKmid_sub : (parabLens4D ∩ {z : Euc4 | (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∈
      lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (r₀ + (5 / 4) * δ_b)}) ⊆ U_in4 := by
    rintro z ⟨hzl, ⟨u, hu, hEq⟩⟩
    refine ⟨⟨u, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hu, hδb_pos]), hEq⟩, ?_⟩
    have hz03 : (WithLp.toLp 2 ![z 0, z 3] : Euc 2) = 0 := by ext i; fin_cases i <;> simp [hzl.1, hzl.2.1]
    rw [hz03, norm_zero]; exact hηf_pos
  obtain ⟨r_in, hrin_pos, hrin_sub⟩ := hK_mid_cpt.exists_thickening_subset_open hUin4_open hKmid_sub
  -- Choose `r_W` and `r_top`!
  let r_W : ℝ := min (min r_out r_in) (min (min η_f (lam_box / 16)) (ρ_c / 32))
  have hrW_pos : 0 < r_W :=
    lt_min (lt_min hrout_pos hrin_pos) (lt_min (lt_min hηf_pos (by positivity)) (by positivity))
  have hrW_out : r_W ≤ r_out := (min_le_left _ _).trans (min_le_left _ _)
  have hrW_in : r_W ≤ r_in := (min_le_left _ _).trans (min_le_right _ _)
  have hrW_eta : r_W ≤ η_f := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrW_lam : r_W ≤ lam_box / 16 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrW_rho : r_W < ρ_c / 8 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith only [hρc0])
  -- Choose `r_top` so `Metric.thickening r_top parabLensBdry4D ⊆ Metric.thickening r_W parabLens4D \ U_in4`
  -- AND `1 - z 1^2 - z 2 ≤ lam_box / 4` on `z 2 > 0 ∧ |z 1| ≤ 1/4`!
  have hbdry_disj_Uin : parabLensBdry4D ⊆
      Metric.thickening r_W parabLens4D ∩
        ({z : Euc4 | (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∉ lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (r₀ + (3 / 2) * δ_b)} ∩
          {z : Euc4 | z 2 < 0 ∨ (1 / 4 : ℝ) < |z 1| ∨ 1 - z 1 ^ 2 - z 2 < lam_box / 4}) := by
    intro z hz
    have hsq1 : z 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [abs_nonneg (z 1), hz.2.2.1]
    refine ⟨Metric.mem_thickening_iff.mpr ⟨z, ⟨hz.1, hz.2.1, hz.2.2.1, by rcases hz.2.2.2 with h | h <;> constructor <;> linarith only [h, hsq1]⟩,
      by simpa using hrW_pos⟩, ?_, ?_⟩
    · rintro ⟨u, hu, hEq⟩
      have hu1 : u ∈ Metric.closedBall (0 : Euc 2) 1 :=
        mem_closedBall_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp hu; dsimp [r₀] at this; linarith only [this, hδb_eps, hε_sq_pos])
      have hint := lensInnerMap_mem_intLens hε0 (by linarith only [hε1]) hu1
      have h0 : lensInnerMap ε u 0 = z 1 := by simpa using congrArg (fun v : Euc 2 => v 0) hEq
      have h1 : lensInnerMap ε u 1 = z 2 := by simpa using congrArg (fun v : Euc 2 => v 1) hEq
      dsimp only at hint; rw [h0, h1] at hint
      rcases hz.2.2.2 with h | h <;> linarith only [hint.2.1, hint.2.2, h]
    · rcases hz.2.2.2 with h | h
      · by_cases hs : (1 / 4 : ℝ) < |z 1|
        · exact Or.inr (Or.inl hs)
        · left; have : z 1 ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith only [abs_nonneg (z 1), not_lt.mp hs]
          linarith only [h, this]
      · right; right; linarith only [h, hlam0]
  have htop_open : IsOpen (Metric.thickening r_W parabLens4D ∩
      ({z : Euc4 | (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∉ lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (r₀ + (3 / 2) * δ_b)} ∩
        {z : Euc4 | z 2 < 0 ∨ (1 / 4 : ℝ) < |z 1| ∨ 1 - z 1 ^ 2 - z 2 < lam_box / 4})) := by
    have hcl_in : IsClosed (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (r₀ + (3 / 2) * δ_b)) :=
      ((isCompact_closedBall (0 : Euc 2) (r₀ + (3 / 2) * δ_b)).image_of_continuousOn
        ((lensInnerMap_contDiffOn hε0).continuousOn.mono fun u hu =>
          (hdom_ball u (by have := mem_closedBall_zero_iff.mp hu; dsimp [r₀] at this; linarith only [this, hδb_eps, hε_sq_pos])).1)).isClosed
    have hp1 : Continuous (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    have hp2 : Continuous (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    exact Metric.isOpen_thickening.inter
      ((hcl_in.preimage euc4_to_lens2D_contDiff.continuous).isOpen_compl.inter
        ((isOpen_lt hp2 continuous_const).union
          ((isOpen_lt continuous_const hp1.abs).union
            (isOpen_lt ((continuous_const.sub (hp1.pow 2)).sub hp2) continuous_const))))
  obtain ⟨r_top0, hrtop0_pos, hrtop0_sub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open htop_open hbdry_disj_Uin
  let r_top : ℝ := min (min r_top0 r_W) (lam_box / 32)
  have hrtop_pos : 0 < r_top := lt_min (lt_min hrtop0_pos hrW_pos) (by positivity)
  have hrtop_le_rW : r_top ≤ r_W := (min_le_left _ _).trans (min_le_right _ _)
  have hrtop_lt_lam : r_top < lam_box / 16 := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hlam0])
  have hrtop_sub : Metric.thickening r_top parabLensBdry4D ⊆
      Metric.thickening r_W parabLens4D ∩
        ({z : Euc4 | (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∉ lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (r₀ + (3 / 2) * δ_b)} ∩
          {z : Euc4 | z 2 < 0 ∨ (1 / 4 : ℝ) < |z 1| ∨ 1 - z 1 ^ 2 - z 2 < lam_box / 4}) :=
    (Metric.thickening_mono ((min_le_left _ _).trans (min_le_left _ _)) _).trans hrtop0_sub
  -- Step 4.3c: Define the glued framed map `Ψ_W`!
  let Ψ_W : Euc4 → M := fun z =>
    if (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) (r₀ + (3 / 2) * δ_b) then
      E_bl (euc2ProdToEuc4 (lensInnerMapInv ε (WithLp.toLp 2 ![z 1, z 2]), WithLp.toLp 2 ![z 0, z 3]))
    else
      Φ_col (collarTwistMap m lam_box z)
  -- Key helper: `z ∈ thickening r_W parabLens4D` splits into `z ∈ U_in4` OR `z ∈ thickening r_out K_out4 ⊆ W_out_good`!
  have hcover_split : ∀ z ∈ Metric.thickening r_W parabLens4D,
      z ∈ U_in4 ∨ z ∈ W_out_good := fun z hz => by
    rcases Metric.mem_thickening_iff.mp hz with ⟨w, hw, hzw⟩
    by_cases hw_in : (WithLp.toLp 2 ![w 1, w 2] : Euc 2) ∈ lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (r₀ + (5 / 4) * δ_b)
    · left; exact hrin_sub (Metric.mem_thickening_iff.mpr ⟨w, ⟨hw, hw_in⟩, lt_of_lt_of_le hzw hrW_in⟩)
    · right
      have hw_out : w ∈ K_out4 := ⟨hw, fun h => hw_in (Set.image_mono Metric.ball_subset_closedBall h)⟩
      exact hrout_sub (Metric.mem_thickening_iff.mpr ⟨w, hw_out, lt_of_lt_of_le hzw hrW_out⟩)
  -- Key overlap equality on `r₀ + δ_b ≤ ‖u‖ < r₀ + 2 * δ_b` and `‖(z 0, z 3)‖ < 2 * η_f`!
  have hoverlap_eq : ∀ z : Euc4, ∀ u : Euc 2,
      (WithLp.toLp 2 ![z 1, z 2] : Euc 2) = lensInnerMap ε u →
      r₀ + δ_b ≤ ‖u‖ → ‖u‖ < r₀ + 2 * δ_b → ‖(WithLp.toLp 2 ![z 0, z 3] : Euc 2)‖ < 2 * η_f →
      E_bl (euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3])) = Φ_col (collarTwistMap m lam_box z) := fun z u hEq hu1 hu2 hv => by
    have hu_lt1 : ‖u‖ ≤ 1 := by dsimp [r₀] at hu2; linarith only [hu2, hδb_eps, hε_sq_pos]
    have hE := hEbl_outer (euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3]))
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu1)
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu2)
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv)
    have harg : (WithLp.toLp 2 ![euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3]) 2,
        lensInnerMap ε (euc4ToEuc2Prod (euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3]))).1 0,
        lensInnerMap ε (euc4ToEuc2Prod (euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3]))).1 1,
        euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3]) 3] : Euc4) = z := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, ← hEq]
      ext i; fin_cases i <;> rfl
    rw [harg] at hE
    rw [hE]; congr 1
    by_cases hz1 : |z 1| ≤ 1 / 2
    · have htop_m : (3 / 4 : ℝ) * ε < 1 - z 1 ^ 2 - z 2 := by
        have hm := lensInnerMap_top_margin hε0 (by linarith only [hε1]) (mem_closedBall_zero_iff.mpr hu_lt1)
          (by rw [← hEq]; exact hz1)
        have h1 : lensInnerMap ε u 0 = z 1 := by rw [← hEq]; rfl
        have h2 : lensInnerMap ε u 1 = z 2 := by rw [← hEq]; rfl
        rwa [h1, h2] at hm
      exact (collarTwistMap_eq_rotNormalMap m hlam0 (lt_trans hlam_eps htop_m)).symm
    · have hge : (1 / 4 : ℝ) ≤ |z 1| := by linarith only [not_le.mp hz1]
      rw [rotNormalMap_eq_self_of_abs_ge m hge, collarTwistMap_eq_self_of_abs_ge m hlam0.ne' hge]
  -- Smoothness and bijective differential of the inner branch `innerMap` on `U_in4`!
  let innerCoord : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (lensInnerMapInv ε (WithLp.toLp 2 ![z 1, z 2]), WithLp.toLp 2 ![z 0, z 3])
  let innerCoordInv : Euc4 → Euc4 := fun w =>
    WithLp.toLp 2 ![w 2, lensInnerMap ε (euc4ToEuc2Prod w).1 0, lensInnerMap ε (euc4ToEuc2Prod w).1 1, w 3]
  have hinner_props : ∀ z ∈ U_in4,
      ContDiffAt ℝ ∞ innerCoord z ∧
      Function.Bijective (fderiv ℝ innerCoord z) ∧
      ‖(euc4ToEuc2Prod (innerCoord z)).1‖ < r₀ + (3 / 2) * δ_b ∧
      ‖(euc4ToEuc2Prod (innerCoord z)).2‖ < η_f := fun z hz => by
    rcases hz.1 with ⟨u, hu, hEq⟩
    have hdom := hdom_ball u (by have := mem_ball_zero_iff.mp hu; dsimp [r₀] at this; linarith only [this, hδb_eps, hε_sq_pos])
    have hpS2 : (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∈ {p : Euc 2 | p 0 ^ 2 < 1 ∧ (p 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2} := by
      rw [← hEq]; refine ⟨hdom.2, ?_⟩
      change ((1 - ε) * u 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2
      rw [mul_div_cancel_left₀ (u 0) (by linarith only [hε_32] : (1 - ε) ≠ 0)]; exact hdom.1
    have hS2_open : IsOpen {p : Euc 2 | p 0 ^ 2 < 1 ∧ (p 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2} :=
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const).inter
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.div_const (1 - ε)).pow 2) continuous_const)
    have hinv_at : ContDiffAt ℝ ∞ (lensInnerMapInv ε) (WithLp.toLp 2 ![z 1, z 2]) :=
      (lensInnerMapInv_contDiffOn hε0 (by linarith only [hε1])).contDiffAt (hS2_open.mem_nhds hpS2)
    have hic_at : ContDiffAt ℝ ∞ innerCoord z := by
      have h1 : ContDiffAt ℝ ∞ (lensInnerMapInv ε ∘ fun w : Euc4 => (WithLp.toLp 2 ![w 1, w 2] : Euc 2)) z :=
        hinv_at.comp z euc4_to_lens2D_contDiff.contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun w : Euc4 => (WithLp.toLp 2 ![w 0, w 3] : Euc 2)) z :=
        euc4_to_norm2D_contDiff.contDiffAt
      exact euc2ProdToEuc4_contDiff'.contDiffAt.comp z (h1.prodMk h2)
    have hic_val : innerCoord z = euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3]) := by
      dsimp only [innerCoord]; rw [← hEq, lensInnerMapInv_lensInnerMap hε0 (by linarith only [hε1]) hdom.1 hdom.2]
    have hinv_sm_at : ContDiffAt ℝ ∞ innerCoordInv (innerCoord z) := by
      have h1 : ContDiffAt ℝ ∞ (fun w : Euc4 => lensInnerMap ε (euc4ToEuc2Prod w).1) (innerCoord z) :=
        ((lensInnerMap_contDiffOn hε0).contDiffAt
          ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const).mem_nhds
            (by rw [hic_val, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hdom.1))).comp (innerCoord z)
          (contDiff_fst.comp (by
            have : ContDiff ℝ ∞ euc4ToEuc2Prod := by
              have h1' : ContDiff ℝ ∞ (fun w : Euc4 => (WithLp.toLp 2 ![w 0, w 1] : Euc 2)) :=
                (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
                  fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff;
                                   exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff])
              have h2' : ContDiff ℝ ∞ (fun w : Euc4 => (WithLp.toLp 2 ![w 2, w 3] : Euc 2)) :=
                (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
                  fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff;
                                   exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff])
              exact h1'.prodMk h2'
            exact this)).contDiffAt
      have hpi : ContDiffAt ℝ ∞ (fun w : Euc4 => fun k : Fin 4 =>
          (![w 2, lensInnerMap ε (euc4ToEuc2Prod w).1 0, lensInnerMap ε (euc4ToEuc2Prod w).1 1, w 3] : Fin 4 → ℝ) k) (innerCoord z) := by
        rw [contDiffAt_pi]; intro k; fin_cases k
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffAt
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp _ h1
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp _ h1
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp _ hpi
    have hev_id : (innerCoordInv ∘ innerCoord) =ᶠ[𝓝 z] id := by
      filter_upwards [(hS2_open.preimage euc4_to_lens2D_contDiff.continuous).mem_nhds hpS2] with w hw
      dsimp only [Function.comp_def, innerCoordInv, innerCoord]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, lensInnerMap_lensInnerMapInv hε0 (by linarith only [hε1]) hw.1 hw.2]
      ext i; fin_cases i <;> rfl
    have hcomp_id : (fderiv ℝ innerCoordInv (innerCoord z)).comp (fderiv ℝ innerCoord z) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have h1 := ((hinv_sm_at.differentiableAt (by simp)).hasFDerivAt.comp z
        (hic_at.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hev_id.fderiv_eq, fderiv_id] at h1; exact h1.symm
    have hbij : Function.Bijective (fderiv ℝ innerCoord z) := by
      have hinj : Function.Injective (fderiv ℝ innerCoord z) := fun a b hab => by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp_id
        have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp_id
        dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [← h1, hab, h2]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    refine ⟨hic_at, hbij, ?_, ?_⟩
    · rw [hic_val, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_zero_iff.mp hu
    · rw [hic_val, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2
  -- Prove `ContMDiffOn` and `bij_fderiv` of `Ψ_W` on `Metric.thickening r_W parabLens4D`!
  have hΨ_loc : ∀ z ∈ Metric.thickening r_W parabLens4D,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_W z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) z) := by
    intro z hz
    -- Case A: `z ∈ U_in4` (open!) — on `U_in4`, `Ψ_W = E_bl ∘ innerCoord` identically!
    by_cases hzin : z ∈ U_in4
    · have hev : Ψ_W =ᶠ[𝓝 z] (E_bl ∘ innerCoord) :=
        Filter.eventually_of_mem (hUin4_open.mem_nhds hzin) fun w hw => by
          dsimp only [Ψ_W, Function.comp_def, innerCoord]; exact ite_eq_left hw.1
      obtain ⟨hic_at, hic_bij, hu_lt, hv_lt⟩ := hinner_props z hzin
      have hEbl_dom_open : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r₀ + 2 * δ_b ∧ ‖(euc4ToEuc2Prod w).2‖ < 2 * η_f} :=
        (isOpen_lt (continuous_fst.comp (by
          have h1' : Continuous (fun w : Euc4 => (WithLp.toLp 2 ![w 0, w 1] : Euc 2)) :=
            (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
              fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous;
                               exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous])
          have h2' : Continuous (fun w : Euc4 => (WithLp.toLp 2 ![w 2, w 3] : Euc 2)) :=
            (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
              fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous;
                               exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous])
          exact h1'.prodMk h2')).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp (by
          have h1' : Continuous (fun w : Euc4 => (WithLp.toLp 2 ![w 0, w 1] : Euc 2)) :=
            (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
              fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous;
                               exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous])
          have h2' : Continuous (fun w : Euc4 => (WithLp.toLp 2 ![w 2, w 3] : Euc 2)) :=
            (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
              fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous;
                               exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous])
          exact h1'.prodMk h2')).norm continuous_const)
      have hic_mem : innerCoord z ∈ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r₀ + 2 * δ_b ∧ ‖(euc4ToEuc2Prod w).2‖ < 2 * η_f} :=
        ⟨by linarith only [hu_lt, hδb_pos], by linarith only [hv_lt, hηf_pos]⟩
      have hEbl_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_bl (innerCoord z) :=
        hEbl_sm.contMDiffAt (hEbl_dom_open.mem_nhds hic_mem)
      have hΨ_sm_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_W z :=
        (hEbl_at.comp z hic_at.contMDiffAt).congr_of_eventuallyEq hev
      -- For bijectivity: either `‖u‖ ≤ r₀ + δ_b` (use `hEbl_bij`) OR `r₀ + δ_b < ‖u‖` (use `hoverlap_eq` + `W_out_good`)!
      by_cases hu_le : ‖(euc4ToEuc2Prod (innerCoord z)).1‖ ≤ r₀ + δ_b
      · refine ⟨hΨ_sm_at, ?_⟩
        have hch_eq : Ψ_W z = E_bl (innerCoord z) := hev.eq_of_nhds
        have hev_ch : (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) =ᶠ[𝓝 z] ((chartAt Euc4 (E_bl (innerCoord z)) ∘ E_bl) ∘ innerCoord) := by
          rw [hch_eq]; exact hev.fun_comp (chartAt Euc4 (E_bl (innerCoord z)))
        rw [hev_ch.fderiv_eq]
        have hd_eE : DifferentiableAt ℝ (chartAt Euc4 (E_bl (innerCoord z)) ∘ E_bl) (innerCoord z) := by
          have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (E_bl (innerCoord z))) (E_bl (innerCoord z)) :=
            contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (E_bl (innerCoord z)))
              (mem_chart_source Euc4 (E_bl (innerCoord z)))
          exact (contMDiffAt_iff_contDiffAt.mp (hc.comp (innerCoord z) hEbl_at)).differentiableAt (by simp)
        have hchain := (hd_eE.hasFDerivAt.comp z (hic_at.differentiableAt (by simp)).hasFDerivAt).fderiv
        rw [hchain]
        exact (hEbl_bij (innerCoord z) hu_le hv_lt.le).comp hic_bij
      · push Not at hu_le
        -- Open overlap `r₀ + δ_b < ‖u‖ < r₀ + (3/2) * δ_b`: `Ψ_W =ᶠ Φ_col ∘ rotNormalMap m`!
        refine ⟨hΨ_sm_at, ?_⟩
        have hU_ov_open : IsOpen (U_in4 ∩ {w : Euc4 | r₀ + δ_b < ‖(euc4ToEuc2Prod (innerCoord w)).1‖}) := by
          have hS2_open : IsOpen {p : Euc 2 | p 0 ^ 2 < 1 ∧ (p 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2} :=
            (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const).inter
              (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.div_const (1 - ε)).pow 2) continuous_const)
          have hcont_on : ContinuousOn (fun w : Euc4 => ‖(euc4ToEuc2Prod (innerCoord w)).1‖) U_in4 := by
            refine (continuous_norm.comp_continuousOn ?_)
            have hinv_c : ContinuousOn (lensInnerMapInv ε) {p : Euc 2 | p 0 ^ 2 < 1 ∧ (p 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2} :=
              (lensInnerMapInv_contDiffOn hε0 (by linarith only [hε1])).continuousOn
            refine (hinv_c.comp euc4_to_lens2D_contDiff.continuous.continuousOn fun w hw => ?_).congr fun w _ => ?_
            · rcases hw.1 with ⟨u, hu, hEq⟩
              have hdom := hdom_ball u (by have := mem_ball_zero_iff.mp hu; dsimp [r₀] at this; linarith only [this, hδb_eps, hε_sq_pos])
              rw [← hEq]; refine ⟨hdom.2, ?_⟩
              change ((1 - ε) * u 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2
              rw [mul_div_cancel_left₀ (u 0) (by linarith only [hε_32] : (1 - ε) ≠ 0)]; exact hdom.1
            · simp [innerCoord, euc4ToEuc2Prod_euc2ProdToEuc4]
          exact hcont_on.isOpen_inter_preimage hUin4_open (isOpen_Ioi (a := r₀ + δ_b))
        have hev_rot : Ψ_W =ᶠ[𝓝 z] (Φ_col ∘ rotNormalMap m) := by
          filter_upwards [hU_ov_open.mem_nhds ⟨hzin, hu_le⟩] with w hw
          dsimp only [Ψ_W, Function.comp_def]
          rw [ite_eq_left hw.1.1]
          rcases hw.1.1 with ⟨u, hu, hEq⟩
          have hdom := hdom_ball u (by have := mem_ball_zero_iff.mp hu; dsimp [r₀] at this; linarith only [this, hδb_eps, hε_sq_pos])
          have hinv_u : lensInnerMapInv ε (WithLp.toLp 2 ![w 1, w 2]) = u := by
            rw [← hEq, lensInnerMapInv_lensInnerMap hε0 (by linarith only [hε1]) hdom.1 hdom.2]
          have hu_gt : r₀ + δ_b < ‖u‖ := by
            have h2 : r₀ + δ_b < ‖(euc4ToEuc2Prod (innerCoord w)).1‖ := hw.2
            dsimp only [innerCoord] at h2
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, hinv_u] at h2
            exact h2
          rw [hinv_u]
          have hE := hEbl_outer (euc2ProdToEuc4 (u, WithLp.toLp 2 ![w 0, w 3]))
            (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu_gt.le)
            (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith only [mem_ball_zero_iff.mp hu, hδb_pos] : ‖u‖ < r₀ + 2 * δ_b))
            (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith only [hw.1.2, hηf_pos] : ‖(WithLp.toLp 2 ![w 0, w 3] : Euc 2)‖ < 2 * η_f))
          have harg : (WithLp.toLp 2 ![euc2ProdToEuc4 (u, WithLp.toLp 2 ![w 0, w 3]) 2,
              lensInnerMap ε (euc4ToEuc2Prod (euc2ProdToEuc4 (u, WithLp.toLp 2 ![w 0, w 3]))).1 0,
              lensInnerMap ε (euc4ToEuc2Prod (euc2ProdToEuc4 (u, WithLp.toLp 2 ![w 0, w 3]))).1 1,
              euc2ProdToEuc4 (u, WithLp.toLp 2 ![w 0, w 3]) 3] : Euc4) = w := by
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, hEq]; ext i; fin_cases i <;> rfl
          rwa [harg] at hE
        have hz_th_half : z ∈ Metric.thickening (ρ_c / 2) parabLensBdry4D := by
          have hout : (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := by
            rintro ⟨v, hv, hEqv⟩
            rcases hzin.1 with ⟨u, hu, hEqu⟩
            have hdomv := hdom_ball v (by have := mem_ball_zero_iff.mp hv; linarith only [this, hε_sq_pos])
            have hdomu := hdom_ball u (by have := mem_ball_zero_iff.mp hu; dsimp [r₀] at this; linarith only [this, hδb_eps, hε_sq_pos])
            have hvu := lensInnerMap_injOn hε0 (by linarith only [hε1]) hdomv hdomu (hEqv.trans hEqu.symm)
            have hinv_u : lensInnerMapInv ε (WithLp.toLp 2 ![z 1, z 2]) = u := by
              rw [← hEqu, lensInnerMapInv_lensInnerMap hε0 (by linarith only [hε1]) hdomu.1 hdomu.2]
            have hu_gt : r₀ + δ_b < ‖u‖ := by
              have := hu_le; simp only [innerCoord, euc4ToEuc2Prod_euc2ProdToEuc4, hinv_u] at this; exact this
            rw [← hvu] at hu_gt; have := mem_ball_zero_iff.mp hv; dsimp [r₀] at hu_gt; linarith only [this, hu_gt, hδb_pos, hε_sq_pos]
          have hth := thickening_parabLens4D_compl_sub_bdry hε0 hε1 hrW_pos hz hout
          exact Metric.thickening_mono (by linarith only [hε_rho, hrW_rho, hρc0] : 15 * ε + r_W ≤ ρ_c / 2) _ hth
        have hrot_mem : rotNormalMap m z ∈ Metric.thickening ρ_c parabLensBdry4D := by
          rcases Metric.mem_thickening_iff.mp hz_th_half with ⟨b, hb, hzb⟩
          refine Metric.mem_thickening_iff.mpr ⟨b, hb, ?_⟩
          have hdist_eq : dist (rotNormalMap m z) b = dist z b := by
            rw [dist_eq_norm, dist_eq_norm]
            have hsq : ‖rotNormalMap m z - b‖ ^ 2 = ‖z - b‖ ^ 2 := by
              unfold rotNormalMap; split_ifs with hpos
              · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
                simp only [PiLp.sub_apply, hb.1, hb.2.1, sub_zero, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
                  Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
                linear_combination (z 0 ^ 2 + z 3 ^ 2) * Real.cos_sq_add_sin_sq (multiBdyTwistAngle m (z 1))
              · rfl
            nlinarith only [hsq, norm_nonneg (rotNormalMap m z - b), norm_nonneg (z - b)]
          rw [hdist_eq]; linarith only [hzb, hρc0]
        have hrot_at : ContDiffAt ℝ ∞ (rotNormalMap m) z :=
          (rotNormalMap_contDiffOn m (by linarith only [hρc1])).contDiffAt (Metric.isOpen_thickening.mem_nhds hz_th_half)
        have hΦ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (rotNormalMap m z) :=
          hΦ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hrot_mem)
        have hch_eq : Ψ_W z = Φ_col (rotNormalMap m z) := hev_rot.eq_of_nhds
        have hev_ch : (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) =ᶠ[𝓝 z]
            ((chartAt Euc4 (Φ_col (rotNormalMap m z)) ∘ Φ_col) ∘ rotNormalMap m) := by
          rw [hch_eq]; exact hev_rot.fun_comp (chartAt Euc4 (Φ_col (rotNormalMap m z)))
        rw [hev_ch.fderiv_eq]
        have hd_eΦ : DifferentiableAt ℝ (chartAt Euc4 (Φ_col (rotNormalMap m z)) ∘ Φ_col) (rotNormalMap m z) := by
          have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Φ_col (rotNormalMap m z))) (Φ_col (rotNormalMap m z)) :=
            contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
          exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hΦ_at)).differentiableAt (by simp)
        have hchain := (hd_eΦ.hasFDerivAt.comp z (hrot_at.differentiableAt (by simp)).hasFDerivAt).fderiv
        rw [hchain]
        exact (hΦ_bij _ hrot_mem).comp (rotNormalMap_bijective_fderiv m (by linarith only [hρc1]) hz_th_half)
    · -- Case B: `z ∉ U_in4`, so `z ∈ W_out_good`! And `Ψ_W =ᶠ Φ_col ∘ collarTwistMap m lam_box` near `z`!
      have hz_Wout : z ∈ W_out_good := (hcover_split z hz).resolve_left hzin
      have hU_out_open : IsOpen (W_out_good ∩
          {w : Euc4 | (WithLp.toLp 2 ![w 1, w 2] : Euc 2) ∉ lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (r₀ + δ_b)} ∩
          {w : Euc4 | ‖(WithLp.toLp 2 ![w 0, w 3] : Euc 2)‖ < 2 * η_f}) := by
        have hcl : IsClosed (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (r₀ + δ_b)) :=
          ((isCompact_closedBall (0 : Euc 2) (r₀ + δ_b)).image_of_continuousOn
            ((lensInnerMap_contDiffOn hε0).continuousOn.mono fun u hu =>
              (hdom_ball u (by have := mem_closedBall_zero_iff.mp hu; dsimp [r₀] at this; linarith only [this, hδb_eps, hε_sq_pos])).1)).isClosed
        exact (hWout_open.inter (hcl.preimage euc4_to_lens2D_contDiff.continuous).isOpen_compl).inter
          (isOpen_lt euc4_to_norm2D_contDiff.continuous.norm continuous_const)
      have hz_norm_lt : ‖(WithLp.toLp 2 ![z 0, z 3] : Euc 2)‖ < η_f := by
        rcases Metric.mem_thickening_iff.mp hz with ⟨w, hw, hzw⟩
        have hle : ‖(WithLp.toLp 2 ![z 0, z 3] : Euc 2)‖ ≤ dist z w := by
          rw [dist_eq_norm]
          have hsq : ‖(WithLp.toLp 2 ![z 0, z 3] : Euc 2)‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
            simp only [PiLp.sub_apply, hw.1, hw.2.1, sub_zero, Matrix.cons_val_zero,
              Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            nlinarith only [sq_nonneg (z 1 - w 1), sq_nonneg (z 2 - w 2)]
          nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![z 0, z 3] : Euc 2), norm_nonneg (z - w)]
        exact (hle.trans_lt hzw).trans_le hrW_eta
      have hz_not_closed : (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∉ lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (r₀ + δ_b) := by
        rintro ⟨u, hu, hEq⟩
        exact hzin ⟨⟨u, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hu, hδb_pos]), hEq⟩, hz_norm_lt⟩
      have hev : Ψ_W =ᶠ[𝓝 z] (Φ_col ∘ collarTwistMap m lam_box) := by
        filter_upwards [hU_out_open.mem_nhds ⟨⟨hz_Wout, hz_not_closed⟩,
          show ‖(WithLp.toLp 2 ![z 0, z 3] : Euc 2)‖ < 2 * η_f by linarith only [hz_norm_lt, hηf_pos]⟩] with w hw
        dsimp only [Ψ_W, Function.comp_def]
        by_cases hwin : (WithLp.toLp 2 ![w 1, w 2] : Euc 2) ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) (r₀ + (3 / 2) * δ_b)
        · rw [ite_eq_left hwin]
          rcases hwin with ⟨u, hu, hEq⟩
          have hdom := hdom_ball u (by have := mem_ball_zero_iff.mp hu; dsimp [r₀] at this; linarith only [this, hδb_eps, hε_sq_pos])
          have hinv_u : lensInnerMapInv ε (WithLp.toLp 2 ![w 1, w 2]) = u := by
            rw [← hEq, lensInnerMapInv_lensInnerMap hε0 (by linarith only [hε1]) hdom.1 hdom.2]
          rw [hinv_u]
          have hu_ge : r₀ + δ_b ≤ ‖u‖ := by
            by_contra hlt; exact hw.1.2 ⟨u, mem_closedBall_zero_iff.mpr (not_le.mp hlt).le, hEq⟩
          exact hoverlap_eq w u hEq.symm hu_ge (by linarith only [mem_ball_zero_iff.mp hu, hδb_pos]) hw.2
        · exact ite_eq_right hwin
      have hCT_at : ContDiffAt ℝ ∞ (collarTwistMap m lam_box) z := hCT_sm.contDiffAt (hdomCT_open.mem_nhds hz_Wout.1.1)
      have hΦ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (collarTwistMap m lam_box z) :=
        hΦ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hz_Wout.1.2)
      refine ⟨(hΦ_at.comp z hCT_at.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
      have hch_eq : Ψ_W z = Φ_col (collarTwistMap m lam_box z) := hev.eq_of_nhds
      have hev_ch : (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) =ᶠ[𝓝 z]
          ((chartAt Euc4 (Φ_col (collarTwistMap m lam_box z)) ∘ Φ_col) ∘ collarTwistMap m lam_box) := by
        rw [hch_eq]; exact hev.fun_comp (chartAt Euc4 (Φ_col (collarTwistMap m lam_box z)))
      rw [hev_ch.fderiv_eq]
      have hd_eΦ : DifferentiableAt ℝ (chartAt Euc4 (Φ_col (collarTwistMap m lam_box z)) ∘ Φ_col) (collarTwistMap m lam_box z) := by
        have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Φ_col (collarTwistMap m lam_box z))) (Φ_col (collarTwistMap m lam_box z)) :=
          contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
        exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hΦ_at)).differentiableAt (by simp)
      have hchain := (hd_eΦ.hasFDerivAt.comp z (hCT_at.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hchain]
      exact (hΦ_bij _ hz_Wout.1.2).comp (bijective_of_det_ne_zero4D hz_Wout.2.2)
  -- Helper: Every `z ∈ Metric.thickening r_W parabLens4D` maps into `E_bl_img ∪ Φ_col_img`!
  let E_img : Set M := E_bl '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ r₀ + δ_b ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ η_f}
  let Φ_img : Set M := Φ_col '' Metric.thickening ρ_c parabLensBdry4D
  have hΨ_img_sub : Ψ_W '' Metric.thickening r_W parabLens4D ⊆ E_img ∪ Φ_img := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzin : (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) (r₀ + (3 / 2) * δ_b)
    · dsimp only [Ψ_W]; rw [ite_eq_left hzin]
      rcases hzin with ⟨u, hu, hEq⟩
      have hdom := hdom_ball u (by have := mem_ball_zero_iff.mp hu; dsimp [r₀] at this; linarith only [this, hδb_eps, hε_sq_pos])
      have hinv_u : lensInnerMapInv ε (WithLp.toLp 2 ![z 1, z 2]) = u := by
        rw [← hEq, lensInnerMapInv_lensInnerMap hε0 (by linarith only [hε1]) hdom.1 hdom.2]
      rw [hinv_u]
      have hz_norm_lt : ‖(WithLp.toLp 2 ![z 0, z 3] : Euc 2)‖ < η_f := by
        rcases Metric.mem_thickening_iff.mp hz with ⟨w, hw, hzw⟩
        have hle : ‖(WithLp.toLp 2 ![z 0, z 3] : Euc 2)‖ ≤ dist z w := by
          rw [dist_eq_norm]
          have hsq : ‖(WithLp.toLp 2 ![z 0, z 3] : Euc 2)‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
            simp only [PiLp.sub_apply, hw.1, hw.2.1, sub_zero, Matrix.cons_val_zero,
              Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            nlinarith only [sq_nonneg (z 1 - w 1), sq_nonneg (z 2 - w 2)]
          nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![z 0, z 3] : Euc 2), norm_nonneg (z - w)]
        exact (hle.trans_lt hzw).trans_le hrW_eta
      by_cases hu_le : ‖u‖ ≤ r₀ + δ_b
      · left; exact ⟨euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3]),
          ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu_le,
           by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hz_norm_lt.le⟩, rfl⟩
      · right
        have hu_ge : r₀ + δ_b ≤ ‖u‖ := (not_le.mp hu_le).le
        have hE := hEbl_outer (euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3]))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu_ge)
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith only [mem_ball_zero_iff.mp hu, hδb_pos] : ‖u‖ < r₀ + 2 * δ_b))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith only [hz_norm_lt, hηf_pos] : ‖(WithLp.toLp 2 ![z 0, z 3] : Euc 2)‖ < 2 * η_f))
        have harg : (WithLp.toLp 2 ![euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3]) 2,
            lensInnerMap ε (euc4ToEuc2Prod (euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3]))).1 0,
            lensInnerMap ε (euc4ToEuc2Prod (euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3]))).1 1,
            euc2ProdToEuc4 (u, WithLp.toLp 2 ![z 0, z 3]) 3] : Euc4) = z := by
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, hEq]; ext i; fin_cases i <;> rfl
        rw [harg] at hE; rw [hE]
        have hout : (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := by
          rintro ⟨v, hv, hEqv⟩
          have hdomv := hdom_ball v (by have := mem_ball_zero_iff.mp hv; linarith only [this, hε_sq_pos])
          have hvu := lensInnerMap_injOn hε0 (by linarith only [hε1]) hdomv hdom (hEqv.trans hEq.symm)
          rw [← hvu] at hu_ge; have := mem_ball_zero_iff.mp hv; dsimp [r₀] at hu_ge; linarith only [this, hu_ge, hδb_pos, hε_sq_pos]
        have hz_th := Metric.thickening_mono (by linarith only [hε_rho, hrW_rho, hρc0] : 15 * ε + r_W ≤ ρ_c / 2) _
          (thickening_parabLens4D_compl_sub_bdry hε0 hε1 hrW_pos hz hout)
        rcases Metric.mem_thickening_iff.mp hz_th with ⟨b, hb, hzb⟩
        refine ⟨rotNormalMap m z, Metric.mem_thickening_iff.mpr ⟨b, hb, ?_⟩, rfl⟩
        have hdist_eq : dist (rotNormalMap m z) b = dist z b := by
          rw [dist_eq_norm, dist_eq_norm]
          have hsq : ‖rotNormalMap m z - b‖ ^ 2 = ‖z - b‖ ^ 2 := by
            unfold rotNormalMap; split_ifs with hpos
            · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
              simp only [PiLp.sub_apply, hb.1, hb.2.1, sub_zero, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
                Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
              linear_combination (z 0 ^ 2 + z 3 ^ 2) * Real.cos_sq_add_sin_sq (multiBdyTwistAngle m (z 1))
            · rfl
          nlinarith only [hsq, norm_nonneg (rotNormalMap m z - b), norm_nonneg (z - b)]
        rw [hdist_eq]; linarith only [hzb, hρc0]
    · right
      dsimp only [Ψ_W]; rw [ite_eq_right hzin]
      have hz_Wout : z ∈ W_out_good := (hcover_split z hz).resolve_left (fun h => hzin h.1)
      exact ⟨collarTwistMap m lam_box z, hz_Wout.1.2, rfl⟩
  have hΨ_disj_K : Disjoint (Ψ_W '' Metric.thickening r_W parabLens4D) K_fill :=
    ((hEbl_disj.mono_right Set.subset_union_left).union_left hΦ_disj_K).mono_left hΨ_img_sub
  have hΨ_small : HasControlDiameter r δ_W (Ψ_W '' Metric.thickening r_W parabLens4D) := by
    have hΦ_d1 : HasControlDiameter r δ_1 Φ_img :=
      hasControlDiameter_mono_radius (fun t => (hδ_loop_le t).trans
        ((hδ_chain1 t).trans (chainControlRadius_le_self δ_1 (by omega) t))) hΦ_small
    let u_sh : Euc 2 := WithLp.toLp 2 ![r₀, (0 : ℝ)]
    have hu_sh_n : ‖u_sh‖ = r₀ := by
      have hsq : ‖u_sh‖ ^ 2 = r₀ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u_sh, Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg u_sh, hr0_gt]
    let p_sh : M := g u_sh
    have hp_E : p_sh ∈ E_img :=
      ⟨euc2ProdToEuc4 (u_sh, 0),
       ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4, hu_sh_n] using hδb_pos.le,
        by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hηf_pos.le⟩,
       hEbl_core u_sh (mem_closedBall_zero_iff.mpr (by rw [hu_sh_n]; dsimp [r₀]; linarith only [hδb_pos]))⟩
    have hp_Φ : p_sh ∈ Φ_img := by
      have h1 : p_sh = Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u_sh 0, lensInnerMap ε u_sh 1, 0]) :=
        hg_col u_sh (hD2V (mem_closedBall_zero_iff.mpr (by rw [hu_sh_n]; dsimp [r₀]; linarith only [hε_sq_pos])))
          (by rw [hu_sh_n]; dsimp [r₀]; linarith only [hε_sq_pos])
      rw [h1]
      have hout : lensInnerMap ε u_sh ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := by
        rintro ⟨v, hv, hEq⟩
        have hvu := lensInnerMap_injOn hε0 (by linarith only [hε1])
          (hdom_ball v (by have := mem_ball_zero_iff.mp hv; linarith only [this, hε_sq_pos]))
          (hdom_ball u_sh (by rw [hu_sh_n]; dsimp [r₀]; linarith only [hε_sq_pos])) hEq
        rw [mem_ball_zero_iff, hvu, hu_sh_n] at hv; dsimp [r₀] at hv; linarith only [hv, hε_sq_pos]
      have hlens : lensInnerMap ε u_sh ∈ parabLens2D := by
        have h := lensInnerMap_mem_intLens hε0 (by linarith only [hε1])
          (mem_closedBall_zero_iff.mpr (by rw [hu_sh_n]; dsimp [r₀]; linarith only [hε_sq_pos]))
        exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
      obtain ⟨q, hq, hpq⟩ := lensInnerMap_compl_close_bdry hε0 hε1 hlens hout
      refine ⟨WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u_sh 0, lensInnerMap ε u_sh 1, 0],
        Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0], ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩, rfl⟩
      have hd : dist (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u_sh 0, lensInnerMap ε u_sh 1, 0] : Euc4)
          (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) = dist (lensInnerMap ε u_sh) q := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u_sh 0, lensInnerMap ε u_sh 1, 0] : Euc4) -
            WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]‖ ^ 2 = ‖lensInnerMap ε u_sh - q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]; simp
        nlinarith only [hsq, norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u_sh 0, lensInnerMap ε u_sh 1, 0] : Euc4) -
          WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]), norm_nonneg (lensInnerMap ε u_sh - q)]
      rw [hd]; linarith only [hpq, hε_rho, hρc0]
    refine (hasControlDiameter_of_chain (N := 2) (by omega) fun x hx y hy => ?_).mono hΨ_img_sub
    have hhop : ∀ z ∈ E_img ∪ Φ_img, dist (r z) (r p_sh) < δ_1 (r z) ∧ dist (r p_sh) (r z) < δ_1 (r p_sh) := fun z hz => by
      rcases hz with hzE | hzΦ
      · exact ⟨hEbl_small z hzE p_sh hp_E, hEbl_small p_sh hp_E z hzE⟩
      · exact ⟨hΦ_d1 z hzΦ p_sh hp_Φ, hΦ_d1 p_sh hp_Φ z hzΦ⟩
    refine ⟨![x, p_sh, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact lt_of_lt_of_le (hhop x hx).1 (hδ_chain2 _)
    · exact lt_of_lt_of_le (hhop y hy).2 (hδ_chain2 _)
  -- Agreement with `Φ_col ∘ topTwistDiffeo m` near `parabLensBdry4D`, and with `Φ_col` on `parabSheetF`/`parabSheetG`!
  have heq_topTwist : ∀ z ∈ Metric.thickening r_top parabLensBdry4D, Ψ_W z = Φ_col (topTwistDiffeo m z) := fun z hz => by
    have hsub := hrtop_sub hz
    have hnot : (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (r₀ + (3 / 2) * δ_b) :=
      fun h => hsub.2.1 (Set.image_mono Metric.ball_subset_closedBall h)
    dsimp only [Ψ_W]; rw [ite_eq_right hnot]; congr 1
    rcases hsub.2.2 with hz2 | hz1 | htop
    · unfold collarTwistMap topTwistDiffeo; rw [ite_eq_right (not_lt.mpr hz2.le), ite_eq_right (not_lt.mpr hz2.le)]
    · rw [collarTwistMap_eq_self_of_abs_ge m hlam0.ne' hz1.le, topTwistDiffeo_eq_self_of_abs_ge m hz1.le]
    · exact collarTwistMap_eq_topTwistDiffeo m hlam0 htop.le
  have heq_F : ∀ s t : ℝ, |s| ≤ 1 + r_top / 8 → |t| < r_top / 8 →
      Ψ_W (parabSheetF (WithLp.toLp 2 ![s, t])) = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) := fun s t hs ht => by
    let s₀ : ℝ := max (-1) (min 1 s)
    have hs₀_abs : |s₀| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hss₀ : |s - s₀| ≤ r_top / 8 := by
      dsimp only [s₀]
      rcases le_or_gt s 1 with h1 | h1
      · rcases le_or_gt (-1) s with h2 | h2
        · rw [min_eq_right h1, max_eq_right h2, sub_self, abs_zero]; linarith only [hrtop_pos]
        · rw [min_eq_right h1, max_eq_left h2.le, abs_le]; constructor <;> linarith only [(abs_le.mp hs).1, h2]
      · rw [min_eq_left h1.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), abs_le]
        constructor <;> linarith only [(abs_le.mp hs).2, h1]
    have hmem_th : parabSheetF (WithLp.toLp 2 ![s, t]) ∈ Metric.thickening r_top parabLensBdry4D := by
      refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s₀, s₀ ^ 2 - 1, 0], ⟨rfl, rfl, hs₀_abs, Or.inl rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hdiff_sq : |s ^ 2 - s₀ ^ 2| ≤ 3 * (r_top / 8) := by
        have hfac : s ^ 2 - s₀ ^ 2 = (s + s₀) * (s - s₀) := by ring
        have hsum : |s + s₀| ≤ 3 := by
          have : r_top / 8 ≤ 1 := by linarith only [hrtop_lt_lam, hlam1]
          exact (abs_add_le s s₀).trans (by linarith only [hs, hs₀_abs, this])
        rw [hfac, abs_mul]
        exact mul_le_mul hsum hss₀ (abs_nonneg _) (by norm_num)
      have hsq : ‖parabSheetF (WithLp.toLp 2 ![s, t]) - WithLp.toLp 2 ![(0 : ℝ), s₀, s₀ ^ 2 - 1, 0]‖ ^ 2 < r_top ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, parabSheetF, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_zero, sub_self,
          Real.norm_eq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
        have hsub2 : s ^ 2 - 1 - (s₀ ^ 2 - 1) = s ^ 2 - s₀ ^ 2 := by ring
        rw [hsub2]
        have h1 : |s - s₀| ^ 2 ≤ (r_top / 8) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hss₀ 2
        have h2 : |s ^ 2 - s₀ ^ 2| ^ 2 ≤ (3 * (r_top / 8)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff_sq 2
        have h3 : |t| ^ 2 < (r_top / 8) ^ 2 := pow_lt_pow_left₀ ht (abs_nonneg t) (by norm_num)
        nlinarith only [h1, h2, h3, sq_pos_of_pos hrtop_pos]
      nlinarith only [hsq, norm_nonneg (parabSheetF (WithLp.toLp 2 ![s, t]) - WithLp.toLp 2 ![(0 : ℝ), s₀, s₀ ^ 2 - 1, 0]), hrtop_pos]
    rw [heq_topTwist _ hmem_th, topTwistDiffeo_fixes_parabSheetF]
  have heq_G : ∀ t s : ℝ, |s| ≤ 1 + r_top / 8 → |t| < r_top / 8 →
      Ψ_W (parabSheetG (WithLp.toLp 2 ![t, s])) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) := fun t s hs ht => by
    let s₀ : ℝ := max (-1) (min 1 s)
    have hs₀_abs : |s₀| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hss₀ : |s - s₀| ≤ r_top / 8 := by
      dsimp only [s₀]
      rcases le_or_gt s 1 with h1 | h1
      · rcases le_or_gt (-1) s with h2 | h2
        · rw [min_eq_right h1, max_eq_right h2, sub_self, abs_zero]; linarith only [hrtop_pos]
        · rw [min_eq_right h1, max_eq_left h2.le, abs_le]; constructor <;> linarith only [(abs_le.mp hs).1, h2]
      · rw [min_eq_left h1.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), abs_le]
        constructor <;> linarith only [(abs_le.mp hs).2, h1]
    have hmem_th : parabSheetG (WithLp.toLp 2 ![t, s]) ∈ Metric.thickening r_top parabLensBdry4D := by
      refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s₀, 1 - s₀ ^ 2, 0], ⟨rfl, rfl, hs₀_abs, Or.inr rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hdiff_sq : |s₀ ^ 2 - s ^ 2| ≤ 3 * (r_top / 8) := by
        have hfac : s₀ ^ 2 - s ^ 2 = -(s + s₀) * (s - s₀) := by ring
        have hsum : |s + s₀| ≤ 3 := by
          have : r_top / 8 ≤ 1 := by linarith only [hrtop_lt_lam, hlam1]
          exact (abs_add_le s s₀).trans (by linarith only [hs, hs₀_abs, this])
        rw [hfac, abs_mul, abs_neg]
        exact mul_le_mul hsum hss₀ (abs_nonneg _) (by norm_num)
      have hsq : ‖parabSheetG (WithLp.toLp 2 ![t, s]) - WithLp.toLp 2 ![(0 : ℝ), s₀, 1 - s₀ ^ 2, 0]‖ ^ 2 < r_top ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, parabSheetG, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_zero, sub_self,
          Real.norm_eq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
        have hsub2 : 1 - s ^ 2 - (1 - s₀ ^ 2) = s₀ ^ 2 - s ^ 2 := by ring
        rw [hsub2]
        have h1 : |s - s₀| ^ 2 ≤ (r_top / 8) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hss₀ 2
        have h2 : |s₀ ^ 2 - s ^ 2| ^ 2 ≤ (3 * (r_top / 8)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff_sq 2
        have h3 : |t| ^ 2 < (r_top / 8) ^ 2 := pow_lt_pow_left₀ ht (abs_nonneg t) (by norm_num)
        nlinarith only [h1, h2, h3, sq_pos_of_pos hrtop_pos]
      nlinarith only [hsq, norm_nonneg (parabSheetG (WithLp.toLp 2 ![t, s]) - WithLp.toLp 2 ![(0 : ℝ), s₀, 1 - s₀ ^ 2, 0]), hrtop_pos]
    rw [heq_topTwist _ hmem_th, topTwistDiffeo_fixes_parabSheetG]
  -- Core properties of `wCore p := Ψ_W (0, p 0, p 1, 0)` on `parabLens2D`!
  let wCore : Euc 2 → M := fun p => Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  have hwCore_in_eq : ∀ u : Euc 2, ‖u‖ ≤ r₀ + δ_b → wCore (lensInnerMap ε u) = g u := by
    intro u hu
    have hdom := hdom_ball u (by dsimp [r₀] at hu; linarith only [hu, hδb_eps, hε_sq_pos])
    have hmem : (WithLp.toLp 2 ![lensInnerMap ε u 0, lensInnerMap ε u 1] : Euc 2) = lensInnerMap ε u := by
      ext i; fin_cases i <;> rfl
    dsimp only [wCore, Ψ_W]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [hmem]
    rw [ite_eq_left ⟨u, mem_ball_zero_iff.mpr (by linarith only [hu, hδb_pos]), rfl⟩]
    rw [lensInnerMapInv_lensInnerMap hε0 (by linarith only [hε1]) hdom.1 hdom.2]
    have h0 : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
    rw [h0]; exact hEbl_core u (mem_closedBall_zero_iff.mpr hu)
  have hwCore_out_eq : ∀ p ∈ parabLens2D, p ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2 / 8) →
      wCore p = Φ_col (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) := by
    intro p hp hout
    have hp_vec : (WithLp.toLp 2 ![p 0, p 1] : Euc 2) = p := by ext i; fin_cases i <;> rfl
    dsimp only [wCore, Ψ_W]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    by_cases hpin : (WithLp.toLp 2 ![p 0, p 1] : Euc 2) ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) (r₀ + (3 / 2) * δ_b)
    · rw [ite_eq_left hpin]
      rw [hp_vec] at hpin ⊢
      rcases hpin with ⟨u, hu, hEq⟩
      have hdom := hdom_ball u (by have := mem_ball_zero_iff.mp hu; dsimp [r₀] at this; linarith only [this, hδb_eps, hε_sq_pos])
      rw [← hEq, lensInnerMapInv_lensInnerMap hε0 (by linarith only [hε1]) hdom.1 hdom.2]
      have hu_ge : 1 - ε ^ 2 / 8 ≤ ‖u‖ := by
        by_contra hlt; exact hout ⟨u, mem_ball_zero_iff.mpr (not_le.mp hlt), hEq⟩
      have h0 : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
      rw [h0]
      have hfix_ct : collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0]) =
          WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0] := by
        by_cases hs : |lensInnerMap ε u 0| ≤ 1 / 2
        · have htm := lensInnerMap_top_margin hε0 (by linarith only [hε1])
            (mem_closedBall_zero_iff.mpr (by have := mem_ball_zero_iff.mp hu; dsimp [r₀] at this; linarith only [this, hδb_eps, hε_sq_pos])) hs
          rw [collarTwistMap_eq_rotNormalMap m hlam0 (lt_trans hlam_eps htm)]
          unfold rotNormalMap; split_ifs <;> (ext i; fin_cases i <;> simp)
        · exact collarTwistMap_eq_self_of_abs_ge m hlam0.ne' (by change 1 / 4 ≤ |lensInnerMap ε u 0|; linarith only [not_le.mp hs])
      rw [hfix_ct]
      by_cases hu_le : ‖u‖ ≤ r₀ + δ_b
      · rw [hEbl_core u (mem_closedBall_zero_iff.mpr hu_le)]
        exact hg_col u (hD2V (mem_closedBall_zero_iff.mpr (by dsimp [r₀] at hu_le; linarith only [hu_le, hδb_eps, hε_sq_pos])))
          hu_ge
      · have hE := hEbl_outer (euc2ProdToEuc4 (u, 0))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (not_le.mp hu_le).le)
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith only [mem_ball_zero_iff.mp hu, hδb_pos] : ‖u‖ < r₀ + 2 * δ_b))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mul_pos two_pos hηf_pos)
        rw [hE]; congr 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; unfold rotNormalMap; split_ifs <;> (ext i; fin_cases i <;> simp [euc2ProdToEuc4])
    · rw [ite_eq_right hpin]
  have hwCore_D1_eq : ∀ u : Euc 2, ‖u‖ ≤ 1 → wCore (lensInnerMap ε u) = g u := by
    intro u hu
    by_cases hu_le : ‖u‖ ≤ r₀ + δ_b
    · exact hwCore_in_eq u hu_le
    · have hu_ge8 : 1 - ε ^ 2 / 8 ≤ ‖u‖ := by dsimp [r₀] at hu_le; linarith only [not_le.mp hu_le, hδb_pos, hε_sq_pos]
      have hl := lensInnerMap_mem_intLens hε0 (by linarith only [hε1]) (mem_closedBall_zero_iff.mpr hu)
      have hout8 : lensInnerMap ε u ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2 / 8) := by
        rintro ⟨v, hv, hEqv⟩
        have hvu := lensInnerMap_injOn hε0 (by linarith only [hε1])
          (hdom_ball v (by have := mem_ball_zero_iff.mp hv; linarith only [this, hε_sq_pos]))
          (hdom_ball u (by linarith only [hu, hε_sq_pos])) hEqv
        rw [hvu] at hv; have := mem_ball_zero_iff.mp hv; linarith only [this, hu_ge8]
      rw [hwCore_out_eq _ ⟨hl.1.le, hl.2.1.le, hl.2.2.le⟩ hout8, hg_col u (hD2V (mem_closedBall_zero_iff.mpr hu)) hu_ge8]
      congr 1
      by_cases hs : |lensInnerMap ε u 0| ≤ 1 / 2
      · have htm := lensInnerMap_top_margin hε0 (by linarith only [hε1]) (mem_closedBall_zero_iff.mpr hu) hs
        rw [collarTwistMap_eq_rotNormalMap m hlam0 (lt_trans hlam_eps htm)]
        unfold rotNormalMap; split_ifs <;> (ext i; fin_cases i <;> simp)
      · exact collarTwistMap_eq_self_of_abs_ge m hlam0.ne' (by change 1 / 4 ≤ |lensInnerMap ε u 0|; linarith only [not_le.mp hs])
  -- Immersion of `wCore` on `parabLens2D` (direct from `hΨ_loc`!)
  have hwCore_imm : ∀ p ∈ parabLens2D, IsManifoldImmersionAt 2 4 wCore p := by
    intro p hp
    let z : Euc4 := WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]
    have hz_mem : z ∈ Metric.thickening r_W parabLens4D :=
      Metric.mem_thickening_iff.mpr ⟨z, ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, by simpa using hrW_pos⟩
    have hbij := (hΨ_loc z hz_mem).2
    have hsm_Ψ := (hΨ_loc z hz_mem).1
    have hd_eΨ : DifferentiableAt ℝ (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) z := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Ψ_W z)) (Ψ_W z) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp z hsm_Ψ)).differentiableAt (by simp)
    have hlin : (fun q : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4)) =
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun k : Fin 4 =>
            match k with
            | ⟨0, _⟩ => (0 : Euc 2 →L[ℝ] ℝ)
            | ⟨1, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
            | ⟨2, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
            | ⟨3, _⟩ => (0 : Euc 2 →L[ℝ] ℝ)) := by
      funext q; ext k; fin_cases k <;> rfl
    have hchain : fderiv ℝ (chartAt Euc4 (wCore p) ∘ wCore) p =
        (fderiv ℝ (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) z).comp
          (fderiv ℝ (fun q : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4)) p) :=
      (hd_eΨ.hasFDerivAt.comp p (euc2_core_to_euc4_contDiff.differentiable (by simp) p).hasFDerivAt).fderiv
    change Function.Injective (fderiv ℝ (chartAt Euc4 (wCore p) ∘ wCore) p)
    rw [hchain]
    refine hbij.1.comp ?_
    rw [hlin, ContinuousLinearMap.fderiv]
    intro v₁ v₂ hEq
    have h1 := congrArg (fun w : Euc4 => w 1) hEq
    have h2 := congrArg (fun w : Euc4 => w 2) hEq
    ext i; fin_cases i <;> [exact h1; exact h2]
  -- Helper: Local range equality for `wCore` vs `g` on `lensInnerMap ε '' ball 0 1`!
  have hwCore_range_eq_g : ∀ u : Euc 2, ‖u‖ < 1 →
      LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (lensInnerMap ε u)) ∘ wCore) (lensInnerMap ε u)).toLinearMap =
      LinearMap.range (fderiv ℝ (chartAt Euc4 (g u) ∘ g) u).toLinearMap := by
    intro u hu
    have hdom := hdom_ball u (by linarith only [hu, hε_sq_pos])
    have hEq_pt : wCore (lensInnerMap ε u) = g u := hwCore_D1_eq u hu.le
    have hev : (chartAt Euc4 (g u) ∘ g) =ᶠ[𝓝 u] ((chartAt Euc4 (wCore (lensInnerMap ε u)) ∘ wCore) ∘ lensInnerMap ε) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)] with v hv
      simp only [Function.comp_def, hEq_pt, hwCore_D1_eq v (mem_ball_zero_iff.mp hv).le]
    have hz_mem : (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0] : Euc4) ∈
        Metric.thickening r_W parabLens4D := by
      have hl := lensInnerMap_mem_intLens hε0 (by linarith only [hε1]) (mem_closedBall_zero_iff.mpr hu.le)
      exact Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0],
        ⟨rfl, rfl, hl.1.le, hl.2.1.le, hl.2.2.le⟩, by simpa using hrW_pos⟩
    have hd_w : DifferentiableAt ℝ (chartAt Euc4 (wCore (lensInnerMap ε u)) ∘ wCore) (lensInnerMap ε u) := by
      have hsm := ((hΨ_loc _ hz_mem).1).comp (lensInnerMap ε u) euc2_core_to_euc4_contDiff.contMDiff.contMDiffAt
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (wCore (lensInnerMap ε u))) (wCore (lensInnerMap ε u)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp (lensInnerMap ε u) hsm)).differentiableAt (by simp)
    have hd_l : DifferentiableAt ℝ (lensInnerMap ε) u :=
      ((lensInnerMap_contDiffOn hε0).contDiffAt
        ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const).mem_nhds hdom.1)).differentiableAt (by simp)
    have hchain := (hd_w.hasFDerivAt.comp u hd_l.hasFDerivAt).fderiv
    rw [hev.fderiv_eq, hchain]
    have hsurj := (lensInnerMap_bijective_fderiv hε0 (by linarith only [hε1]) hdom.1 hdom.2).2
    ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    constructor
    · rintro ⟨w, rfl⟩; obtain ⟨v, rfl⟩ := hsurj w; exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨fderiv ℝ (lensInnerMap ε) u v, rfl⟩
  -- Helper: Band `r₁ ≤ ‖u‖ ≤ 1 - ε²/8` cannot meet `K_outer` under `wCore`!
  have hband_imposs : ∀ (u q : Euc 2), r₁ ≤ ‖u‖ → ‖u‖ ≤ 1 - ε ^ 2 / 8 → q ∈ K_outer →
      wCore (lensInnerMap ε u) ≠ wCore q := by
    intro u q hu1 hu2 hq hEq
    have hq_Kcol : q ∈ K_col := hKouter_sub_Kcol hq
    have hEq' : g u = Φ_col (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])) := by
      rw [← hwCore_D1_eq u (by linarith only [hu2, hε_sq_pos]), ← hwCore_out_eq q hq.1 hq_Kcol.2]; exact hEq
    by_cases htw : 0 < q 1 ∧ |q 0| < 1 / 4 ∧ 1 - q 0 ^ 2 - q 1 ≤ 34 * lam_box
    · rcases htw with ⟨hq1, hq0, h34⟩
      have hd_ct := collarTwistMap_core_dist_le m hlam0 hq1 hq.1.2.2 h34
      have hd1 : dist (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) (WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0]) =
          1 - q 0 ^ 2 - q 1 := by
        rw [dist_eq_norm]
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) - WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0]‖ ^ 2 =
            (1 - q 0 ^ 2 - q 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_self, Real.norm_eq_abs,
            abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero, sq_abs]
          ring
        nlinarith only [hsq, norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) - WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0]), hq.1.2.2]
      have hth_gap : collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) ∈
          Metric.thickening r_gap parabLensBdry4D :=
        Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0],
          ⟨rfl, rfl, hq.1.1, Or.inr rfl⟩,
          lt_of_le_of_lt (dist_triangle _ (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) _)
            (by rw [hd1]; linarith only [hd_ct, h34, hlam_gap, hlam0])⟩
      exact (hrgap_sub hth_gap).2 ⟨u, mem_closedBall_zero_iff.mpr (by linarith only [hu2, hε_sq_pos]), hEq'⟩
    · have hfix : collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) =
          WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] := by
        by_cases hq1 : 0 < q 1
        · by_cases hq0 : |q 0| < 1 / 4
          · have hgt : 34 * lam_box < 1 - q 0 ^ 2 - q 1 := by
              by_contra hle; exact htw ⟨hq1, hq0, not_lt.mp hle⟩
            rw [collarTwistMap_eq_rotNormalMap m hlam0 hgt]; unfold rotNormalMap; rw [ite_eq_left (by simpa using hq1)]
            ext i; fin_cases i <;> simp
          · exact collarTwistMap_eq_self_of_abs_ge m hlam0.ne' (by change 1 / 4 ≤ |q 0|; exact not_lt.mp hq0)
        · unfold collarTwistMap; exact ite_eq_right (by simpa using hq1)
      rw [hfix] at hEq'
      exact hg_band_disj u hu1 hu2 ⟨q, hq, hEq'.symm⟩
  -- Helper: Both outside `lensInnerMap ε '' ball 0 (1 - ε²/8)` cannot collide under `wCore`!
  have hout8_inj : ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      p ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2 / 8) →
      q ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2 / 8) →
      wCore p = wCore q → p = q := by
    intro p hp q hq hp_in hq_in hEq
    rw [hwCore_out_eq p hp hp_in, hwCore_out_eq q hq hq_in] at hEq
    have hct_in_rho : ∀ v ∈ parabLens2D, v ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2 / 8) →
        collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), v 0, v 1, 0]) ∈
          Metric.thickening ρ_c parabLensBdry4D := fun v hv hvout => by
      have hout2 : v ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := fun h =>
        hvout (Set.image_mono (Metric.ball_subset_ball (by linarith only [hε_sq_pos])) h)
      obtain ⟨b, hb, hvb⟩ := lensInnerMap_compl_close_bdry hε0 hε1 hv hout2
      have hv_th4 : (WithLp.toLp 2 ![(0 : ℝ), v 0, v 1, 0] : Euc4) ∈ Metric.thickening (ρ_c / 4) parabLensBdry4D := by
        refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), b 0, b 1, 0], ⟨rfl, rfl, hb.1, hb.2⟩, ?_⟩
        have hd : dist (WithLp.toLp 2 ![(0 : ℝ), v 0, v 1, 0] : Euc4) (WithLp.toLp 2 ![(0 : ℝ), b 0, b 1, 0]) = dist v b := by
          rw [dist_eq_norm, dist_eq_norm]
          have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), v 0, v 1, 0] : Euc4) - WithLp.toLp 2 ![(0 : ℝ), b 0, b 1, 0]‖ ^ 2 = ‖v - b‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]; simp
          nlinarith only [hsq, norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), v 0, v 1, 0] : Euc4) - WithLp.toLp 2 ![(0 : ℝ), b 0, b 1, 0]), norm_nonneg (v - b)]
        rw [hd]; linarith only [hvb, hε_rho, hρc0]
      by_cases htop : 0 < v 1 ∧ |v 0| < 1 / 4 ∧ 1 - v 0 ^ 2 - v 1 ≤ 34 * lam_box
      · rcases htop with ⟨hv1, hv0, h34⟩
        have hd_ct : dist (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), v 0, v 1, 0]))
            (WithLp.toLp 2 ![(0 : ℝ), v 0, v 1, 0]) ≤ 81 * lam_box :=
          collarTwistMap_core_dist_le m hlam0 hv1 hv.2.2 h34
        rcases Metric.mem_thickening_iff.mp hv_th4 with ⟨b', hb', hvb'⟩
        exact Metric.mem_thickening_iff.mpr ⟨b', hb', lt_of_le_of_lt (dist_triangle _ _ b') (by linarith only [hd_ct, hvb', hlam_rho, hρc0])⟩
      · have hfix : collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), v 0, v 1, 0]) =
            WithLp.toLp 2 ![(0 : ℝ), v 0, v 1, 0] := by
          by_cases hv1 : 0 < v 1
          · by_cases hv0 : |v 0| < 1 / 4
            · have hgt : 34 * lam_box < 1 - v 0 ^ 2 - v 1 := by
                by_contra hle; exact htop ⟨hv1, hv0, not_lt.mp hle⟩
              rw [collarTwistMap_eq_rotNormalMap m hlam0 hgt]; unfold rotNormalMap; rw [ite_eq_left (by simpa using hv1)]
              ext i; fin_cases i <;> simp
            · exact collarTwistMap_eq_self_of_abs_ge m hlam0.ne' (by change 1 / 4 ≤ |v 0|; exact not_lt.mp hv0)
          · unfold collarTwistMap; exact ite_eq_right (by simpa using hv1)
        rw [hfix]; exact Metric.thickening_mono (by linarith only [hρc0]) _ hv_th4
    have hct_eq := hΦ_inj (hct_in_rho p hp hp_in) (hct_in_rho q hq hq_in) hEq
    exact collarTwistMap_core_injOn m hlam0 hlam1 hp hq hct_eq
  -- Global self-transversality & interior double points of `wCore` on `parabLens2D`!
  have hwCore_dp_props : ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q → wCore p = wCore q →
      (p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D) ∧ IsManifoldTransverseAt 4 wCore wCore p q := by
    -- Helper lemma for the mixed case `p = lensInnerMap ε u` (`‖u‖ < r₁`) and `q ∈ K_outer`:
    have hmixed : ∀ (u : Euc 2) (q : Euc 2), ‖u‖ < r₁ → q ∈ K_outer →
        wCore (lensInnerMap ε u) = wCore q →
        (lensInnerMap ε u ∈ parabLensInt2D ∧ q ∈ parabLensInt2D) ∧
          IsManifoldTransverseAt 4 wCore wCore (lensInnerMap ε u) q := by
      intro u q hu hq hEq
      have hu1 : u ∈ Metric.closedBall (0 : Euc 2) 1 :=
        mem_closedBall_zero_iff.mpr (by linarith only [hu, hr1_lt_8, hε_sq_pos])
      have hp_int : lensInnerMap ε u ∈ parabLensInt2D :=
        lensInnerMap_mem_intLens hε0 (by linarith only [hε1]) hu1
      have hq_Kcol : q ∈ K_col := hKouter_sub_Kcol hq
      have hEq' : g u = Φ_col (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])) := by
        rw [← hwCore_D1_eq u (by linarith only [hu, hr1_lt_8, hε_sq_pos]),
          ← hwCore_out_eq q hq.1 hq_Kcol.2]; exact hEq
      -- Cannot lie in the boundary-twist band `0 < q 1 ∧ |q 0| < 1/4 ∧ 1 - q 0^2 - q 1 ≤ 34 * lam_box`!
      have hnot_tw : ¬ (0 < q 1 ∧ |q 0| < 1 / 4 ∧ 1 - q 0 ^ 2 - q 1 ≤ 34 * lam_box) := by
        rintro ⟨hq1, hq0, h34⟩
        have hcl := multiBdyTwist4D_core_close m hlam0 (q 0) (1 - q 0 ^ 2 - q 1)
          (by linarith only [hq.1.2.2]) (by linarith only [h34, hlam0])
        have hct_dist : dist (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]))
            (WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0]) < r_gap := by
          have hd1 : dist (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4)
              (WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0]) = 1 - q 0 ^ 2 - q 1 := by
            rw [dist_eq_norm]
            have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) -
                WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0]‖ ^ 2 = (1 - q 0 ^ 2 - q 1) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
              simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_self,
                Real.norm_eq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero, sq_abs]
              ring
            nlinarith only [hsq, norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) -
              WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0]), hq.1.2.2]
          have hd2 : dist (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]))
              (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) ≤ 81 * lam_box :=
            collarTwistMap_core_dist_le m hlam0 hq1 hq.1.2.2 h34
          calc dist (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]))
                (WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0])
              ≤ dist (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]))
                  (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) +
                dist (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) (WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0]) := dist_triangle _ _ _
            _ ≤ 81 * lam_box + 34 * lam_box := by linarith only [hd1, hd2, h34]
            _ < r_gap := by linarith only [hlam_gap, hlam0]
        have hmem_rgap : collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) ∈
            Metric.thickening r_gap parabLensBdry4D :=
          Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0], ⟨rfl, rfl, hq.1.1, Or.inr rfl⟩, hct_dist⟩
        exact (hrgap_sub hmem_rgap).2 (hEq' ▸ ⟨u, hu1, rfl⟩)
      -- Therefore `collarTwistMap m lam_box` equals `rotNormalMap m` (or `id`) in a neighborhood of `(0, q 0, q 1, 0)`!
      have hct_fix_q : collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) =
          WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] := by
        by_cases hq1 : 0 < q 1
        · by_cases hq0 : |q 0| < 1 / 4
          · have hgt : 34 * lam_box < 1 - q 0 ^ 2 - q 1 := by
              by_contra hle; exact hnot_tw ⟨hq1, hq0, not_lt.mp hle⟩
            rw [collarTwistMap_eq_rotNormalMap m hlam0 hgt]; unfold rotNormalMap; rw [ite_eq_left (by simpa using hq1)]
            ext i; fin_cases i <;> simp
          · exact collarTwistMap_eq_self_of_abs_ge m hlam0.ne' (not_lt.mp hq0)
        · unfold collarTwistMap; exact ite_eq_right (by simpa using hq1)
      rw [hct_fix_q] at hEq'
      -- `q ∈ parabLensInt2D` because `g u ∉ Φ_col '' parabLensBdry4D`!
      have hq_int : q ∈ parabLensInt2D := by
        have hnot_bdry : (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) ∉ parabLensBdry4D := fun hb =>
          Set.disjoint_left.mp hg_disj ⟨u, hu1, rfl⟩ (Or.inr ⟨_, hb, hEq'.symm⟩)
        refine ⟨?_, ?_, ?_⟩
        · by_contra hge
          have h1 : |q 0| = 1 := le_antisymm hq.1.1 (not_lt.mp hge)
          have hsq : q 0 ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
          have hq10 : q 1 = 0 := by linarith only [hq.1.2.1, hq.1.2.2, hsq]
          exact hnot_bdry ⟨rfl, rfl, hq.1.1, Or.inl (by change q 1 = q 0 ^ 2 - 1; linarith only [hq10, hsq])⟩
        · exact lt_of_le_of_ne hq.1.2.1 (fun h => hnot_bdry ⟨rfl, rfl, hq.1.1, Or.inl h.symm⟩)
        · exact lt_of_le_of_ne hq.1.2.2 (fun h => hnot_bdry ⟨rfl, rfl, hq.1.1, Or.inr h⟩)
      -- Moreover, `wCore =ᶠ[𝓝 q] (fun v => Φ_col (0, v 0, v 1, 0))`!
      have hev_wCore_q : wCore =ᶠ[𝓝 q] (fun v : Euc 2 => Φ_col (WithLp.toLp 2 ![(0 : ℝ), v 0, v 1, 0])) := by
        have hU_nb : IsOpen ({v : Euc 2 | v ∈ parabLensInt2D} ∩
            {v : Euc 2 | v ∉ lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 - ε ^ 2 / 8)} ∩
            {v : Euc 2 | v 1 < 0 ∨ (1 / 4 : ℝ) < |v 0| ∨ 34 * lam_box < 1 - v 0 ^ 2 - v 1}) := by
          have hcl8 : IsClosed (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 - ε ^ 2 / 8)) :=
            ((isCompact_closedBall (0 : Euc 2) (1 - ε ^ 2 / 8)).image_of_continuousOn
              ((lensInnerMap_contDiffOn hε0).continuousOn.mono fun v hv =>
                (hdom_ball v (by have := mem_closedBall_zero_iff.mp hv; linarith only [this, hε_sq_pos])).1)).isClosed
          have hv0 : Continuous (fun v : Euc 2 => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          have hv1 : Continuous (fun v : Euc 2 => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          exact (isOpen_parabLensInt2D.inter hcl8.isOpen_compl).inter
            ((isOpen_lt hv1 continuous_const).union
              ((isOpen_lt continuous_const hv0.abs).union
                (isOpen_lt continuous_const ((continuous_const.sub (hv0.pow 2)).sub hv1))))
        have hq_not_cl : q ∉ lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 - ε ^ 2 / 8) := fun h =>
          hq.2 (Set.image_mono (Metric.closedBall_subset_ball (by linarith only [hε_sq_pos])) h)
        have hq_tri : q 1 < 0 ∨ (1 / 4 : ℝ) < |q 0| ∨ 34 * lam_box < 1 - q 0 ^ 2 - q 1 := by
          by_cases h1 : q 1 < 0
          · exact Or.inl h1
          · by_cases h0 : (1 / 4 : ℝ) < |q 0|
            · exact Or.inr (Or.inl h0)
            · right; right
              by_cases hq10 : 0 < q 1
              · by_cases hq0' : |q 0| < 1 / 4
                · by_contra hle; exact hnot_tw ⟨hq10, hq0', not_lt.mp hle⟩
                · have hq0eq : |q 0| = 1 / 4 := le_antisymm (not_lt.mp h0) (not_lt.mp hq0')
                  -- Even at `|q 0| = 1/4`, wait: `q 1 < 1 - q 0^2`! What if `1 - q 0^2 - q 1 ≤ 34 * lam_box` at `|q 0| = 1/4`?
                  -- If `1 - q 0^2 - q 1 ≤ 34 * lam_box`, then `dist (0, q 0, q 1, 0) (0, q 0, 1 - q 0^2, 0) ≤ 34 * lam_box < r_gap`,
                  -- CONTRADICTING `hrgap_sub`!
                  by_contra hle; push Not at hle
                  have hmem_rg : (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) ∈ Metric.thickening r_gap parabLensBdry4D := by
                    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0], ⟨rfl, rfl, hq.1.1, Or.inr rfl⟩, ?_⟩
                    rw [dist_eq_norm]
                    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) - WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0]‖ ^ 2 =
                        (1 - q 0 ^ 2 - q 1) ^ 2 := by
                      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
                      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_self,
                        Real.norm_eq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero, sq_abs]
                      ring
                    have hd : ‖(WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) - WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0]‖ =
                        1 - q 0 ^ 2 - q 1 := by
                      nlinarith only [hsq, norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) -
                        WithLp.toLp 2 ![(0 : ℝ), q 0, 1 - q 0 ^ 2, 0]), hq.1.2.2]
                    rw [hd]; linarith only [hle, hlam_gap, hlam0]
                  exact (hrgap_sub hmem_rg).2 (hEq' ▸ ⟨u, hu1, rfl⟩)
              · have hq1eq : q 1 = 0 := le_antisymm (not_lt.mp hq10) (not_lt.mp h1)
                have hq0sq : q 0 ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith only [abs_nonneg (q 0), not_lt.mp h0]
                linarith only [hq1eq, hq0sq, hlam1, hlam0]
        filter_upwards [hU_nb.mem_nhds ⟨⟨hq_int, hq_not_cl⟩, hq_tri⟩] with v hv
        rw [hwCore_out_eq v (parabLensInt2D_subset_parabLens2D hv.1.1)
          (fun h => hv.1.2 (Set.image_mono Metric.ball_subset_closedBall h))]
        congr 1
        rcases hv.2 with hv1 | hv0 | hgt
        · unfold collarTwistMap; exact ite_eq_right (not_lt.mpr hv1.le)
        · exact collarTwistMap_eq_self_of_abs_ge m hlam0.ne' hv0.le
        · rw [collarTwistMap_eq_rotNormalMap m hlam0 hgt]; unfold rotNormalMap; split_ifs <;> (ext i; fin_cases i <;> simp)
      -- Use `hKcol_cov` to transfer transversality from `hg_surfAll (Fin.natAdd B k)`!
      rcases mem_iUnion.mp (hKcol_cov hq_Kcol) with ⟨k, hqk⟩
      let w : Euc 2 := (rad_col k)⁻¹ • (q - c_col k)
      have hw_lt1 : ‖w‖ < 1 := by
        dsimp only [w]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hradcol_pos k), inv_mul_lt_iff₀ (hradcol_pos k), mul_one]
        simpa [Metric.mem_ball, dist_eq_norm] using hqk
      have hcw_eq : c_col k + rad_col k • w = q := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (hradcol_pos k).ne', one_smul, add_sub_cancel]
      have hs_eq : s_col k w = Φ_col (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) := by
        rw [hscol_eq k w (mem_closedBall_zero_iff.mpr hw_lt1.le), hcw_eq]
      have htr_gs := hg_surfAll (Fin.natAdd B k) u (mem_closedBall_zero_iff.mpr hu.le)
        w (mem_closedBall_zero_iff.mpr hw_lt1.le)
      have htr_gs' : IsManifoldTransverseAt 4 g (s_col k) u w := by
        simpa [surfAll, Fin.append_right] using htr_gs
      refine ⟨⟨hp_int, hq_int⟩, fun _ => ?_⟩
      have htr_span := htr_gs' (hEq'.trans hs_eq.symm)
      have hu_lt1 : ‖u‖ < 1 := by linarith only [hu, hr1_lt_8, hε_sq_pos]
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (lensInnerMap ε u)) ∘ wCore) (lensInnerMap ε u)).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (lensInnerMap ε u)) ∘ wCore) q).toLinearMap = ⊤
      rw [hwCore_range_eq_g u hu_lt1]
      have hch_eq : g u = wCore (lensInnerMap ε u) := (hwCore_D1_eq u hu_lt1.le).symm
      rw [← hch_eq]
      -- Connect `range (fderiv (chartAt (g u) ∘ wCore) q)` to `range (fderiv (chartAt (g u) ∘ s_col k) w)`!
      have hrange_q : LinearMap.range (fderiv ℝ (chartAt Euc4 (g u) ∘ wCore) q).toLinearMap =
          LinearMap.range (fderiv ℝ (chartAt Euc4 (g u) ∘ s_col k) w).toLinearMap := by
        have hU_ev := hev_wCore_q
        have haff_cont : Continuous (fun z : Euc 2 => c_col k + rad_col k • z) :=
          continuous_const.add (continuous_id.const_smul (rad_col k))
        have haff_at : Tendsto (fun z : Euc 2 => c_col k + rad_col k • z) (𝓝 w) (𝓝 q) :=
          hcw_eq ▸ haff_cont.continuousAt.tendsto
        have hev_s : (chartAt Euc4 (g u) ∘ s_col k) =ᶠ[𝓝 w]
            ((chartAt Euc4 (g u) ∘ wCore) ∘ fun z : Euc 2 => c_col k + rad_col k • z) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw_lt1),
            haff_at.eventually hU_ev] with z hz1 hz2
          dsimp only [Function.comp_def]
          rw [hscol_eq k z (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz1).le), hz2]
        have hd_wq : DifferentiableAt ℝ (chartAt Euc4 (g u) ∘ wCore) q := by
          have hz_q : (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) ∈ Metric.thickening r_W parabLens4D :=
            Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0],
              ⟨rfl, rfl, hq.1.1, hq.1.2.1, hq.1.2.2⟩, by simpa using hrW_pos⟩
          have hsm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ wCore q :=
            (hΨ_loc _ hz_q).1.comp q euc2_core_to_euc4_contDiff.contMDiff.contMDiffAt
          have hgu_wq : g u = wCore q := hch_eq.trans hEq
          have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (g u)) (wCore q) := by
            rw [← hgu_wq]
            exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (g u)) (mem_chart_source Euc4 (g u))
          exact (contMDiffAt_iff_contDiffAt.mp (hc.comp q hsm)).differentiableAt (by simp)
        have haff_fd : HasFDerivAt (fun z : Euc 2 => c_col k + rad_col k • z)
            (rad_col k • ContinuousLinearMap.id ℝ (Euc 2)) w := by
          have h1 : HasFDerivAt (fun z : Euc 2 => c_col k + rad_col k • z)
              ((0 : Euc 2 →L[ℝ] Euc 2) + rad_col k • ContinuousLinearMap.id ℝ (Euc 2)) w :=
            (hasFDerivAt_const (c_col k) w).fun_add ((hasFDerivAt_id (𝕜 := ℝ) w).const_smul (rad_col k))
          simpa only [zero_add] using h1
        have hd_wq' : HasFDerivAt (chartAt Euc4 (g u) ∘ wCore)
            (fderiv ℝ (chartAt Euc4 (g u) ∘ wCore) q) (c_col k + rad_col k • w) := by
          rw [hcw_eq]; exact hd_wq.hasFDerivAt
        have hchain := (hd_wq'.comp w haff_fd).fderiv
        rw [hev_s.fderiv_eq, hchain]
        ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
          smul_apply, ContinuousLinearMap.id_apply]
        constructor
        · rintro ⟨v, rfl⟩; exact ⟨(rad_col k)⁻¹ • v, by rw [smul_smul, mul_inv_cancel₀ (hradcol_pos k).ne', one_smul]⟩
        · rintro ⟨v, rfl⟩; exact ⟨rad_col k • v, rfl⟩
      rw [hrange_q]; exact htr_span
    -- Helper: both in `lensInnerMap ε '' ball 0 1` handled directly by `hg_transv`!
    have hboth_in : ∀ (u v : Euc 2), ‖u‖ < 1 → ‖v‖ < 1 → u ≠ v →
        wCore (lensInnerMap ε u) = wCore (lensInnerMap ε v) →
        (lensInnerMap ε u ∈ parabLensInt2D ∧ lensInnerMap ε v ∈ parabLensInt2D) ∧
          IsManifoldTransverseAt 4 wCore wCore (lensInnerMap ε u) (lensInnerMap ε v) := by
      intro u v hu hv huv hEq
      have hu1 : u ∈ Metric.closedBall (0 : Euc 2) 1 := mem_closedBall_zero_iff.mpr hu.le
      have hv1 : v ∈ Metric.closedBall (0 : Euc 2) 1 := mem_closedBall_zero_iff.mpr hv.le
      have hguv : g u = g v := by rw [← hwCore_D1_eq u hu.le, ← hwCore_D1_eq v hv.le]; exact hEq
      refine ⟨⟨lensInnerMap_mem_intLens hε0 (by linarith only [hε1]) hu1,
               lensInnerMap_mem_intLens hε0 (by linarith only [hε1]) hv1⟩, fun _ => ?_⟩
      have htr := hg_transv u hu1 v hv1 huv hguv
      have hEq_p : wCore (lensInnerMap ε u) = g u := hwCore_D1_eq u hu.le
      have hEq_q : wCore (lensInnerMap ε v) = g v := hwCore_D1_eq v hv.le
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (lensInnerMap ε u)) ∘ wCore) (lensInnerMap ε u)).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (lensInnerMap ε u)) ∘ wCore) (lensInnerMap ε v)).toLinearMap = ⊤
      have hL := hwCore_range_eq_g u hu
      have hR : LinearMap.range (fderiv ℝ (chartAt Euc4 (g u) ∘ wCore) (lensInnerMap ε v)).toLinearMap =
          LinearMap.range (fderiv ℝ (chartAt Euc4 (g u) ∘ g) v).toLinearMap := by
        rw [hguv]
        have h2 := hwCore_range_eq_g v hv
        rw [hEq_q] at h2
        exact h2
      rw [hL, hEq_p, hR]
      exact htr
    intro p hp q hq hpq hEq
    by_cases hp_in1 : p ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) 1
    · rcases hp_in1 with ⟨u, hu, rfl⟩
      by_cases hq_in1 : q ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) 1
      · rcases hq_in1 with ⟨v, hv, rfl⟩
        exact hboth_in u v (mem_ball_zero_iff.mp hu) (mem_ball_zero_iff.mp hv)
          (fun h => hpq (congrArg (lensInnerMap ε) h)) hEq
      · -- `q ∈ K_outer`! Split on `‖u‖ < r₁`, `r₁ ≤ ‖u‖ ≤ 1 - ε²/8`, or `1 - ε²/8 < ‖u‖`!
        have hq_out : q ∈ K_outer := ⟨hq, hq_in1⟩
        by_cases hu_r1 : ‖u‖ < r₁
        · exact hmixed u q hu_r1 hq_out hEq
        · push Not at hu_r1
          by_cases hu_8 : ‖u‖ ≤ 1 - ε ^ 2 / 8
          · exact False.elim (hband_imposs u q hu_r1 hu_8 hq_out hEq)
          · push Not at hu_8
            have hp_out8 : lensInnerMap ε u ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2 / 8) := by
              rintro ⟨w, hw, hEqw⟩
              have hwu := lensInnerMap_injOn hε0 (by linarith only [hε1])
                (hdom_ball w (by have := mem_ball_zero_iff.mp hw; linarith only [this, hε_sq_pos]))
                (hdom_ball u (by have := mem_ball_zero_iff.mp hu; linarith only [this, hε_sq_pos])) hEqw
              rw [hwu] at hw; have := mem_ball_zero_iff.mp hw; linarith only [this, hu_8]
            exact False.elim (hpq (hout8_inj _ hp q hq hp_out8 (hKouter_sub_Kcol hq_out).2 hEq))
    · -- `p ∈ K_outer`!
      have hp_out : p ∈ K_outer := ⟨hp, hp_in1⟩
      by_cases hq_in1 : q ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) 1
      · rcases hq_in1 with ⟨v, hv, rfl⟩
        by_cases hv_r1 : ‖v‖ < r₁
        · obtain ⟨⟨h1, h2⟩, htr⟩ := hmixed v p hv_r1 hp_out hEq.symm
          refine ⟨⟨h2, h1⟩, fun _ => ?_⟩
          have htr' := htr hEq.symm
          dsimp only [IsManifoldTransverseAt] at htr' ⊢
          rw [hEq, sup_comm]; exact htr'
        · push Not at hv_r1
          by_cases hv_8 : ‖v‖ ≤ 1 - ε ^ 2 / 8
          · exact False.elim (hband_imposs v p hv_r1 hv_8 hp_out hEq.symm)
          · push Not at hv_8
            have hq_out8 : lensInnerMap ε v ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2 / 8) := by
              rintro ⟨w, hw, hEqw⟩
              have hwv := lensInnerMap_injOn hε0 (by linarith only [hε1])
                (hdom_ball w (by have := mem_ball_zero_iff.mp hw; linarith only [this, hε_sq_pos]))
                (hdom_ball v (by have := mem_ball_zero_iff.mp hv; linarith only [this, hε_sq_pos])) hEqw
              rw [hwv] at hw; have := mem_ball_zero_iff.mp hw; linarith only [this, hv_8]
            exact False.elim (hpq (hout8_inj p hp _ hq (hKouter_sub_Kcol hp_out).2 hq_out8 hEq))
      · exact False.elim (hpq (hout8_inj p hp q hq (hKouter_sub_Kcol hp_out).2 (hKouter_sub_Kcol ⟨hq, hq_in1⟩).2 hEq))
  -- Finiteness of all double points of `wCore` on `parabLens2D`!
  have hwCore_fin_dp : {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
      wCore pq.1 = wCore pq.2}.Finite := by
    let U2_core : Set (Euc 2) :=
      (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) ⁻¹' Metric.thickening r_W parabLens4D
    have hU2_open : IsOpen U2_core := Metric.isOpen_thickening.preimage euc2_core_to_euc4_contDiff.continuous
    have hparab_sub_U2 : parabLens2D ⊆ U2_core := fun p hp =>
      Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
        ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, by simpa using hrW_pos⟩
    have hwCore_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ wCore U2_core := fun p hp =>
      ((hΨ_loc _ hp).1.comp p euc2_core_to_euc4_contDiff.contMDiff.contMDiffAt).contMDiffWithinAt
    let K_in_r1 : Set (Euc 2) := lensInnerMap ε '' Metric.closedBall (0 : Euc 2) r₁
    have hKinr1_cpt : IsCompact K_in_r1 :=
      (isCompact_closedBall (0 : Euc 2) r₁).image_of_continuousOn
        ((lensInnerMap_contDiffOn hε0).continuousOn.mono fun u hu =>
          (hdom_ball u (by have := mem_closedBall_zero_iff.mp hu; linarith only [this, hr1_lt_8, hε_sq_pos])).1)
    have hKinr1_sub : K_in_r1 ⊆ parabLens2D := by
      rintro _ ⟨u, hu, rfl⟩
      have h := lensInnerMap_mem_intLens hε0 (by linarith only [hε1])
        (mem_closedBall_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp hu; linarith only [this, hr1_lt_8, hε_sq_pos]))
      exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    have hS_mix_fin : {pq : Euc 2 × Euc 2 | pq.1 ∈ K_in_r1 ∧ pq.2 ∈ K_outer ∧ wCore pq.1 = wCore pq.2}.Finite := by
      refine finite_manifold_transverse_intersections (by omega : 2 + 2 = 4)
        hKinr1_cpt hU2_open (hKinr1_sub.trans hparab_sub_U2) hwCore_sm
        hKouter_cpt hU2_open (Set.sdiff_subset.trans hparab_sub_U2) hwCore_sm fun p hp q hq => ?_
      have hpq : p ≠ q := by
        rintro rfl
        rcases hp with ⟨u, hu, rfl⟩
        exact hq.2 ⟨u, mem_ball_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp hu; linarith only [this, hr1_lt_8, hε_sq_pos]), rfl⟩
      exact fun hEq => (hwCore_dp_props p (hKinr1_sub hp) q hq.1 hpq hEq).2 hEq
    have hS_in_fin : (Prod.map (lensInnerMap ε) (lensInnerMap ε) ''
        {uv : Euc 2 × Euc 2 | uv.1 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ uv.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
          uv.1 ≠ uv.2 ∧ g uv.1 = g uv.2}).Finite := hg_fin_dp.image _
    have hS_sub : {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
        wCore pq.1 = wCore pq.2} ⊆
        (Prod.map (lensInnerMap ε) (lensInnerMap ε) ''
          {uv : Euc 2 × Euc 2 | uv.1 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ uv.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
            uv.1 ≠ uv.2 ∧ g uv.1 = g uv.2}) ∪
        {pq : Euc 2 × Euc 2 | pq.1 ∈ K_in_r1 ∧ pq.2 ∈ K_outer ∧ wCore pq.1 = wCore pq.2} ∪
        (Prod.swap '' {pq : Euc 2 × Euc 2 | pq.1 ∈ K_in_r1 ∧ pq.2 ∈ K_outer ∧ wCore pq.1 = wCore pq.2}) := by
      rintro ⟨p, q⟩ ⟨hp, hq, hpq, hEq⟩
      by_cases hp_in1 : p ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) 1
      · rcases hp_in1 with ⟨u, hu, rfl⟩
        by_cases hq_in1 : q ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) 1
        · rcases hq_in1 with ⟨v, hv, rfl⟩
          left; left
          refine ⟨(u, v), ⟨Metric.ball_subset_closedBall hu, Metric.ball_subset_closedBall hv,
            fun h => hpq (congrArg (lensInnerMap ε) h), ?_⟩, rfl⟩
          rw [← hwCore_D1_eq u (mem_ball_zero_iff.mp hu).le, ← hwCore_D1_eq v (mem_ball_zero_iff.mp hv).le]
          exact hEq
        · have hq_out : q ∈ K_outer := ⟨hq, hq_in1⟩
          by_cases hu_r1 : ‖u‖ ≤ r₁
          · left; right; exact ⟨⟨u, mem_closedBall_zero_iff.mpr hu_r1, rfl⟩, hq_out, hEq⟩
          · push Not at hu_r1
            by_cases hu_8 : ‖u‖ ≤ 1 - ε ^ 2 / 8
            · exact False.elim (hband_imposs u q hu_r1.le hu_8 hq_out hEq)
            · push Not at hu_8
              have hp_out8 : lensInnerMap ε u ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2 / 8) := by
                rintro ⟨w, hw, hEqw⟩
                have hwu := lensInnerMap_injOn hε0 (by linarith only [hε1])
                  (hdom_ball w (by have := mem_ball_zero_iff.mp hw; linarith only [this, hε_sq_pos]))
                  (hdom_ball u (by have := mem_ball_zero_iff.mp hu; linarith only [this, hε_sq_pos])) hEqw
                rw [hwu] at hw; have := mem_ball_zero_iff.mp hw; linarith only [this, hu_8]
              exact False.elim (hpq (hout8_inj _ hp q hq hp_out8 (hKouter_sub_Kcol hq_out).2 hEq))
      · have hp_out : p ∈ K_outer := ⟨hp, hp_in1⟩
        by_cases hq_in1 : q ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) 1
        · rcases hq_in1 with ⟨v, hv, rfl⟩
          by_cases hv_r1 : ‖v‖ ≤ r₁
          · right; exact ⟨(lensInnerMap ε v, p), ⟨⟨v, mem_closedBall_zero_iff.mpr hv_r1, rfl⟩, hp_out, hEq.symm⟩, rfl⟩
          · push Not at hv_r1
            by_cases hv_8 : ‖v‖ ≤ 1 - ε ^ 2 / 8
            · exact False.elim (hband_imposs v p hv_r1.le hv_8 hp_out hEq.symm)
            · push Not at hv_8
              have hq_out8 : lensInnerMap ε v ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2 / 8) := by
                rintro ⟨w, hw, hEqw⟩
                have hwv := lensInnerMap_injOn hε0 (by linarith only [hε1])
                  (hdom_ball w (by have := mem_ball_zero_iff.mp hw; linarith only [this, hε_sq_pos]))
                  (hdom_ball v (by have := mem_ball_zero_iff.mp hv; linarith only [this, hε_sq_pos])) hEqw
                rw [hwv] at hw; have := mem_ball_zero_iff.mp hw; linarith only [this, hv_8]
              exact False.elim (hpq (hout8_inj p hp _ hq (hKouter_sub_Kcol hp_out).2 hq_out8 hEq))
        · exact False.elim (hpq (hout8_inj p hp q hq (hKouter_sub_Kcol hp_out).2 (hKouter_sub_Kcol ⟨hq, hq_in1⟩).2 hEq))
    exact ((hS_in_fin.union hS_mix_fin).union (hS_mix_fin.image Prod.swap)).subset hS_sub
  -- Assemble the `FramedWhitneyDiscOnCollar4D` record and the 3 postconditions!
  let W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col :=
    { m := m
      ε := ε
      lam_box := lam_box
      r_W := r_W
      r_top := r_top
      hε_pos := hε0
      hε_le := le_rfl
      hlam_pos := hlam0
      hlam_lt := hlam1
      hrW_pos := hrW_pos
      hrW_lt := hrW_rho
      hrtop_pos := hrtop_pos
      hrtop_le := hrtop_le_rW
      hrtop_lt := hrtop_lt_lam
      Ψ_W := Ψ_W
      contMDiffOn_Ψ := fun z hz => (hΨ_loc z hz).1.contMDiffWithinAt
      bij_fderiv_Ψ := fun z hz => (hΨ_loc z hz).2
      eq_topTwist_near_bdry := heq_topTwist
      eq_parabSheetF := heq_F
      eq_parabSheetG := heq_G
      disj_K := hΨ_disj_K
      small := hΨ_small
      core_imm := hwCore_imm
      core_self_transv := fun p hp q hq hpq hEq => (hwCore_dp_props p hp q hq hpq hEq).2 hEq
      core_finite_dp := hwCore_fin_dp
      core_dp_int := fun p hp q hq hpq hEq => (hwCore_dp_props p hp q hq hpq hEq).1
      core_outer_eq_collarTwist := hwCore_out_eq }
  refine ⟨W, ?_, ?_, ?_⟩
  · intro j p hp y hy
    rcases hp with ⟨u, hu, rfl⟩
    have hu_r1 : u ∈ Metric.closedBall (0 : Euc 2) r₁ := Metric.closedBall_subset_closedBall hr1_gt_4.le hu
    have hu_lt1 : ‖u‖ < 1 := by have := mem_closedBall_zero_iff.mp hu; linarith only [this, hε_sq_pos]
    have htr := hg_surfAll (Fin.castAdd N_col j) u hu_r1 y hy
    have htr' : IsManifoldTransverseAt 4 g (surf j) u y := by
      simpa [surfAll, Fin.append_left] using htr
    intro hEq
    change wCore (lensInnerMap ε u) = surf j y at hEq
    have hgu_eq : g u = surf j y := (hwCore_D1_eq u hu_lt1.le).symm.trans hEq
    have hspan := htr' hgu_eq
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (lensInnerMap ε u)) ∘ wCore) (lensInnerMap ε u)).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (lensInnerMap ε u)) ∘ surf j) y).toLinearMap = ⊤
    rw [hwCore_range_eq_g u hu_lt1, hwCore_D1_eq u hu_lt1.le]
    exact hspan
  · rintro _ ⟨u, hu, rfl⟩
    have hu_r1 : u ∈ Metric.closedBall (0 : Euc 2) r₁ := Metric.closedBall_subset_closedBall hr1_gt_4.le hu
    have hu_le1 : ‖u‖ ≤ 1 := by have := mem_closedBall_zero_iff.mp hu; linarith only [this, hε_sq_pos]
    change wCore (lensInnerMap ε u) ∉ P_pts
    rw [hwCore_D1_eq u hu_le1]
    exact hg_P u hu_r1
  · rintro c _ ⟨u, hu, rfl⟩ t ht
    have hu_r1 : u ∈ Metric.closedBall (0 : Euc 2) r₁ := Metric.closedBall_subset_closedBall hr1_gt_4.le hu
    have hu_le1 : ‖u‖ ≤ 1 := by have := mem_closedBall_zero_iff.mp hu; linarith only [this, hε_sq_pos]
    change wCore (lensInnerMap ε u) ≠ curve c t
    rw [hwCore_D1_eq u hu_le1]
    exact hg_curve c u hu_r1 t ht


/-! ## Section 2: Linear Collar Homotopy From `parabLensBdry2D` to `γ_cut` -/

/-- Explicit continuous parameterization of `parabLensBdry2D` from `BoundaryS1`:
upper semicircle maps to the top parabola `y = 1 - x^2` (`parabSheetG`),
lower semicircle maps to the bottom parabola `y = x^2 - 1` (`parabSheetF`). -/
def close3ParabLensBdryParam (z : BoundaryS1) : Euc 2 :=
  WithLp.toLp 2 ![(z.1 : Euc 2) 0,
    if 0 ≤ (z.1 : Euc 2) 1 then 1 - (z.1 : Euc 2) 0 ^ 2 else (z.1 : Euc 2) 0 ^ 2 - 1]

lemma close3ParabLensBdryParam_continuous : Continuous close3ParabLensBdryParam := by
  have h0 : Continuous (fun z : BoundaryS1 => (z.1 : Euc 2) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
  have h1 : Continuous (fun z : BoundaryS1 => (z.1 : Euc 2) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
  have hy : Continuous (fun z : BoundaryS1 =>
      if 0 ≤ (z.1 : Euc 2) 1 then 1 - (z.1 : Euc 2) 0 ^ 2 else (z.1 : Euc 2) 0 ^ 2 - 1) := by
    let S₁ : Set BoundaryS1 := {z | 0 ≤ (z.1 : Euc 2) 1}
    let S₂ : Set BoundaryS1 := {z | (z.1 : Euc 2) 1 ≤ 0}
    have hS₁ : IsClosed S₁ := isClosed_le continuous_const h1
    have hS₂ : IsClosed S₂ := isClosed_le h1 continuous_const
    have hf1 : ContinuousOn (fun z : BoundaryS1 =>
        if 0 ≤ (z.1 : Euc 2) 1 then 1 - (z.1 : Euc 2) 0 ^ 2 else (z.1 : Euc 2) 0 ^ 2 - 1) S₁ :=
      ((continuous_const : Continuous fun _ : BoundaryS1 => (1 : ℝ)).sub (h0.pow 2)).continuousOn.congr fun z hz => ite_eq_left hz
    have hf2 : ContinuousOn (fun z : BoundaryS1 =>
        if 0 ≤ (z.1 : Euc 2) 1 then 1 - (z.1 : Euc 2) 0 ^ 2 else (z.1 : Euc 2) 0 ^ 2 - 1) S₂ :=
      ((h0.pow 2).sub (continuous_const : Continuous fun _ : BoundaryS1 => (1 : ℝ))).continuousOn.congr fun z hz => by
        by_cases hp : 0 ≤ (z.1 : Euc 2) 1
        · rw [ite_eq_left hp]
          have h10 : (z.1 : Euc 2) 1 = 0 := le_antisymm hz hp
          have hsq : (z.1 : Euc 2) 0 ^ 2 + (z.1 : Euc 2) 1 ^ 2 = 1 := by
            have hn := norm_eq_one_of_boundaryS1 z
            have h2 : ‖(z.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
            simpa [Real.norm_eq_abs, sq_abs] using h2
          rw [h10] at hsq
          have h0sq : (z.1 : Euc 2) 0 ^ 2 = 1 := by linarith
          change 1 - (z.1 : Euc 2) 0 ^ 2 = (z.1 : Euc 2) 0 ^ 2 - 1
          linarith
        · exact ite_eq_right hp
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext z; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    exact hf1.union_of_isClosed hf2 hS₁ hS₂
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i <;> [exact h0; exact hy])

lemma close3ParabLensBdryParam_mem (z : BoundaryS1) :
    close3ParabLensBdryParam z ∈ parabLensBdry2D := by
  have hsq : (z.1 : Euc 2) 0 ^ 2 + (z.1 : Euc 2) 1 ^ 2 = 1 := by
    have hn := norm_eq_one_of_boundaryS1 z
    have h2 : ‖(z.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have h0_le : |(z.1 : Euc 2) 0| ≤ 1 := by
    have : (z.1 : Euc 2) 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((z.1 : Euc 2) 1)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg ((z.1 : Euc 2) 0)]
  refine ⟨by simpa [close3ParabLensBdryParam] using h0_le, ?_⟩
  by_cases h1 : 0 ≤ (z.1 : Euc 2) 1
  · right; simp [close3ParabLensBdryParam, h1]
  · left; simp [close3ParabLensBdryParam, h1]

lemma close3_dist_lensInnerMap_bdryParam_lt
    {ε : ℝ} (hε0 : 0 < ε) (hε32 : ε ≤ 1 / 32) (z : BoundaryS1) :
    dist (lensInnerMap ε ((1 - ε ^ 2 / 2) • (z.1 : Euc 2))) (close3ParabLensBdryParam z) < 16 * ε := by
  set r : ℝ := 1 - ε ^ 2 / 2
  have hr_lo : 3 / 4 < r := by dsimp [r]; nlinarith [hε0, hε32]
  have hr_le : r ≤ 1 := by dsimp [r]; nlinarith [hε0]
  have hsq : (z.1 : Euc 2) 0 ^ 2 + (z.1 : Euc 2) 1 ^ 2 = 1 := by
    have hn := norm_eq_one_of_boundaryS1 z
    have h2 : ‖(z.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  set x : ℝ := (z.1 : Euc 2) 0
  set y : ℝ := (z.1 : Euc 2) 1
  have hx_abs : |x| ≤ 1 := by
    have : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
    rw [← sq_abs] at this; nlinarith [abs_nonneg x]
  have hy_abs : |y| ≤ 1 := by
    have : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    rw [← sq_abs] at this; nlinarith [abs_nonneg y]
  -- Coordinate 0 difference: `|(1 - ε) * r * x - x| ≤ 2 * ε`
  have hd0 : |lensInnerMap ε (r • (z.1 : Euc 2)) 0 - close3ParabLensBdryParam z 0| ≤ 2 * ε := by
    have hEq : lensInnerMap ε (r • (z.1 : Euc 2)) 0 - close3ParabLensBdryParam z 0 =
        ((1 - ε) * r - 1) * x := by
      simp [lensInnerMap, close3ParabLensBdryParam, x]; ring
    rw [hEq, abs_mul]
    have hc : |(1 - ε) * r - 1| ≤ 2 * ε := by
      rw [abs_le]; constructor <;> dsimp [r] <;> nlinarith [hε0, hε32]
    nlinarith [abs_nonneg x, abs_nonneg ((1 - ε) * r - 1)]
  -- Coordinate 1 difference:
  set c : ℝ := 1 - r ^ 2 + ε ^ 2
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_le : ε ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by nlinarith only [hε0, hε32]
  have hc_eq : c = 2 * ε ^ 2 - (ε ^ 2) ^ 2 / 4 := by dsimp [c, r]; ring
  have hc_pos : 0 < c := by rw [hc_eq]; nlinarith only [hε2_pos, hε2_le]
  have hc_le : c ≤ 2 * ε ^ 2 := by rw [hc_eq]; nlinarith only [sq_nonneg (ε ^ 2)]
  have hrad_eq : 1 - (r * x) ^ 2 + ε ^ 2 = c + (r * |y|) ^ 2 := by
    dsimp [c]
    have h1 : (r * x) ^ 2 + (r * |y|) ^ 2 = r ^ 2 * (x ^ 2 + y ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    rw [hsq, mul_one] at h1; linarith
  have hden_pos : 0 < Real.sqrt (1 - (r * x) ^ 2 + ε ^ 2) := by
    rw [hrad_eq]; exact Real.sqrt_pos.mpr (by positivity)
  have hsqrt_c_le : Real.sqrt c ≤ 2 * ε := by
    have h1 : Real.sqrt c ≤ Real.sqrt ((2 * ε) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hc_le, hε0])
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hfrac_le1 : r * |y| / Real.sqrt (1 - (r * x) ^ 2 + ε ^ 2) ≤ 1 := by
    rw [div_le_one hden_pos, hrad_eq]
    have h1 : (r * |y|) ^ 2 ≤ c + (r * |y|) ^ 2 := le_add_of_nonneg_left hc_pos.le
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have h1mfrac_le : |y| ^ 2 * (1 - r * |y| / Real.sqrt (1 - (r * x) ^ 2 + ε ^ 2)) ≤ 3 * ε := by
    have hdiff_le : Real.sqrt (c + (r * |y|) ^ 2) - r * |y| ≤ Real.sqrt c := by
      have hsum : Real.sqrt (c + (r * |y|) ^ 2) ≤ Real.sqrt c + r * |y| := by
        have hcr_nn : 0 ≤ Real.sqrt c * (r * |y|) :=
          mul_nonneg (Real.sqrt_nonneg c) (mul_nonneg (by linarith only [hr_lo]) (abs_nonneg y))
        have hsq' : (Real.sqrt (c + (r * |y|) ^ 2)) ^ 2 ≤ (Real.sqrt c + r * |y|) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          have hexp : (Real.sqrt c + r * |y|) ^ 2 = (Real.sqrt c) ^ 2 + 2 * (Real.sqrt c * (r * |y|)) + (r * |y|) ^ 2 := by ring
          rw [hexp, Real.sq_sqrt hc_pos.le]; linarith
        have hsum_nn : 0 ≤ Real.sqrt c + r * |y| :=
          add_nonneg (Real.sqrt_nonneg c) (mul_nonneg (by linarith only [hr_lo]) (abs_nonneg y))
        nlinarith only [hsq', Real.sqrt_nonneg (c + (r * |y|) ^ 2), hsum_nn]
      linarith
    have hy_le_den : r * |y| ≤ Real.sqrt (1 - (r * x) ^ 2 + ε ^ 2) := by
      rw [hrad_eq]
      have h2 := Real.sqrt_le_sqrt (le_add_of_nonneg_left hc_pos.le : (r * |y|) ^ 2 ≤ c + (r * |y|) ^ 2)
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hfrac_eq : 1 - r * |y| / Real.sqrt (1 - (r * x) ^ 2 + ε ^ 2) =
        (Real.sqrt (c + (r * |y|) ^ 2) - r * |y|) / Real.sqrt (1 - (r * x) ^ 2 + ε ^ 2) := by
      rw [← hrad_eq, sub_div, div_self hden_pos.ne']
    rw [hfrac_eq]
    have hy_div_le : |y| / Real.sqrt (1 - (r * x) ^ 2 + ε ^ 2) ≤ 4 / 3 := by
      rw [div_le_iff₀ hden_pos]; nlinarith only [hy_le_den, hr_lo, abs_nonneg y]
    have hmul : |y| ^ 2 * ((Real.sqrt (c + (r * |y|) ^ 2) - r * |y|) / Real.sqrt (1 - (r * x) ^ 2 + ε ^ 2)) =
        |y| * (|y| / Real.sqrt (1 - (r * x) ^ 2 + ε ^ 2)) * (Real.sqrt (c + (r * |y|) ^ 2) - r * |y|) := by ring
    rw [hmul]
    have hnn : 0 ≤ Real.sqrt (c + (r * |y|) ^ 2) - r * |y| := by
      rw [← hrad_eq]; linarith [hy_le_den]
    have hprod_le : |y| * (|y| / Real.sqrt (1 - (r * x) ^ 2 + ε ^ 2)) ≤ 4 / 3 := by
      nlinarith only [hy_abs, abs_nonneg y, hy_div_le, div_nonneg (abs_nonneg y) hden_pos.le]
    nlinarith only [hprod_le, hdiff_le, hsqrt_c_le, hnn, mul_nonneg (abs_nonneg y) (div_nonneg (abs_nonneg y) hden_pos.le)]
  set A : ℝ := (1 - ε) * (1 - ((1 - ε) * (r * x)) ^ 2)
  set B : ℝ := 1 - x ^ 2
  have hB_eq : B = |y| ^ 2 := by dsimp [B]; rw [sq_abs]; linarith [hsq]
  have hAB : |A - B| ≤ 6 * ε := by
    have h2 : A - B = -ε * (1 - x ^ 2) - (1 - ε) * (((1 - ε) * r) ^ 2 - 1) * x ^ 2 := by
      dsimp [A, B]; ring
    rw [h2, abs_le]
    have hx2_le : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hx_abs, abs_nonneg x]
    have h1r_lo : 1 - 2 * ε ≤ (1 - ε) * r := by dsimp [r]; nlinarith only [hε0, hε32, hε2_pos, hε2_le]
    have h1r_hi : (1 - ε) * r ≤ 1 := by nlinarith only [hε0, hε32, hr_lo, hr_le]
    have hcoef_lo : -(4 * ε) ≤ ((1 - ε) * r) ^ 2 - 1 := by nlinarith only [h1r_lo, h1r_hi, hε0, hε32]
    have hcoef_hi : ((1 - ε) * r) ^ 2 - 1 ≤ 0 := by nlinarith only [h1r_lo, h1r_hi, hε0, hε32]
    have hterm_hi : 0 ≤ -(((1 - ε) * r) ^ 2 - 1) * x ^ 2 :=
      mul_nonneg (by linarith only [hcoef_hi]) (sq_nonneg x)
    have hterm_le : -(((1 - ε) * r) ^ 2 - 1) * x ^ 2 ≤ 4 * ε := by
      nlinarith only [hx2_le, sq_nonneg x, hcoef_lo, hcoef_hi, hε0]
    constructor <;> nlinarith only [hx2_le, sq_nonneg x, hterm_hi, hterm_le, hε0, hε32]
  have hd1 : |lensInnerMap ε (r • (z.1 : Euc 2)) 1 - close3ParabLensBdryParam z 1| ≤ 9 * ε := by
    set q : ℝ := r * |y| / Real.sqrt (1 - (r * x) ^ 2 + ε ^ 2)
    have hq_nn : 0 ≤ q := by positivity
    have hq_le1 : q ≤ 1 := hfrac_le1
    have hkey : |A * q - B| ≤ 9 * ε := by
      have hspl : A * q - B = (A - B) * q - B * (1 - q) := by ring
      rw [hspl]
      have htri := abs_sub ((A - B) * q) (B * (1 - q))
      have hB_nn : 0 ≤ B := by rw [hB_eq]; exact sq_nonneg |y|
      rw [abs_mul, abs_of_nonneg hq_nn, abs_mul, abs_of_nonneg hB_nn,
        abs_of_nonneg (sub_nonneg.mpr hq_le1)] at htri
      have h1 : |A - B| * q ≤ 6 * ε := by nlinarith only [hAB, hq_nn, hq_le1, abs_nonneg (A - B)]
      have h2 : B * (1 - q) ≤ 3 * ε := by rwa [hB_eq]
      linarith only [htri, h1, h2]
    by_cases hy0 : 0 ≤ y
    · have hy_eq : |y| = y := abs_of_nonneg hy0
      have hlhs : lensInnerMap ε (r • (z.1 : Euc 2)) 1 - close3ParabLensBdryParam z 1 = A * q - B := by
        simp only [lensInnerMap, close3ParabLensBdryParam, hy0, ite_true, WithLp.ofLp_toLp,
          Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul,
          A, B, q, x, y, hy_eq]
        ring
      rw [hlhs]; exact hkey
    · have hy_eq : |y| = -y := abs_of_neg (not_le.mp hy0)
      have hlhs : lensInnerMap ε (r • (z.1 : Euc 2)) 1 - close3ParabLensBdryParam z 1 = -(A * q - B) := by
        simp only [lensInnerMap, close3ParabLensBdryParam, hy0, ite_false, WithLp.ofLp_toLp,
          Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul,
          A, B, q, x, y, hy_eq]
        ring
      rw [hlhs, abs_neg]; exact hkey
  rw [dist_eq_norm]
  have hsq_norm : ‖lensInnerMap ε (r • (z.1 : Euc 2)) - close3ParabLensBdryParam z‖ ^ 2 < (16 * ε) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    have h0sq : |lensInnerMap ε (r • (z.1 : Euc 2)) 0 - close3ParabLensBdryParam z 0| ^ 2 ≤ (2 * ε) ^ 2 := by
      nlinarith only [hd0, abs_nonneg (lensInnerMap ε (r • (z.1 : Euc 2)) 0 - close3ParabLensBdryParam z 0)]
    have h1sq : |lensInnerMap ε (r • (z.1 : Euc 2)) 1 - close3ParabLensBdryParam z 1| ^ 2 ≤ (9 * ε) ^ 2 := by
      nlinarith only [hd1, abs_nonneg (lensInnerMap ε (r • (z.1 : Euc 2)) 1 - close3ParabLensBdryParam z 1)]
    nlinarith only [h0sq, h1sq, hε0]
  nlinarith only [hsq_norm, norm_nonneg (lensInnerMap ε (r • (z.1 : Euc 2)) - close3ParabLensBdryParam z), hε0]

/-- **Master Framed Immersed Whitney Disc Builder From Explicit Boundary Loop Filling
(`exists_close3_framed_whitney_disc_of_bdry_fill`)**:
Given a collar chart `Φ_col` on `Metric.thickening ρ_c parabLensBdry4D` and ANY explicit continuous
filling disc `D_bdry : C(ClosedD2, M)` of the Whitney boundary circle
`z ↦ Φ_col (0, close3ParabLensBdryParam z 0, close3ParabLensBdryParam z 1, 0)` in `M \ K_fill`
with control diameter `δ_bdry`, glues `D_bdry` across the linear collar homotopy to `γ_cut` via
`swarm_glue_disc_and_boundary_homotopy` and emits a literal `FramedWhitneyDiscOnCollar4D`! -/
theorem exists_close3_framed_whitney_disc_of_bdry_fill
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    {δ_loop δ_bdry δ_fill δ_1 δ_W : ControlRadius}
    (hδ_loop_bdry : ∀ t, δ_loop t ≤ δ_bdry t)
    (hδ_bdry_fill : ∀ t, δ_bdry t ≤ chainControlRadius δ_fill 2 (by omega) t)
    (hδ_loop_fill : ∀ t, δ_loop t ≤ δ_fill t)
    (hδ_chain1 : ∀ t, δ_fill t ≤ chainControlRadius δ_1 2 (by omega) t)
    (hδ_chain2 : ∀ t, δ_1 t ≤ chainControlRadius δ_W 2 (by omega) t)
    {K_fill : Set M} (hK_fill : IsClosed K_fill)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_small : HasControlDiameter r δ_loop (Φ_col '' Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_fill)
    {B : ℕ} {surf : Fin B → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C : ℕ} {K_c : Fin C → Set (Euc 1)} {curve : Fin C → Euc 1 → M}
    (hKc_cpt : ∀ c, IsCompact (K_c c))
    (hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c))
    (D_bdry : C(ClosedD2, M))
    (hDbdry_bdy : ∀ z : BoundaryS1, D_bdry (boundaryS1ToD2 z) =
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), close3ParabLensBdryParam z 0, close3ParabLensBdryParam z 1, 0]))
    (hDbdry_disj : Disjoint (Set.range D_bdry) K_fill)
    (hDbdry_small : HasControlDiameter r δ_bdry (Set.range D_bdry)) :
    ∃ W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col,
      (∀ (j : Fin B), ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (surf j) p y) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4), W.wCore p ∉ P_pts) ∧
      (∀ (c : Fin C), ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ t ∈ K_c c, W.wCore p ≠ curve c t) := by
  let ε : ℝ := min (ρ_c / 64) (1 / 32)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_rho : ε ≤ ρ_c / 64 := min_le_left _ _
  have hε_32 : ε ≤ 1 / 32 := min_le_right _ _
  let r_cut : ℝ := 1 - ε ^ 2 / 2
  let q_in : BoundaryS1 → Euc 2 := fun z => lensInnerMap ε (r_cut • (z.1 : Euc 2))
  have hqin_cont : Continuous q_in := by
    have hsc : Continuous (fun z : BoundaryS1 => r_cut • (z.1 : Euc 2)) :=
      (continuous_const : Continuous fun _ : BoundaryS1 => r_cut).smul continuous_subtype_val
    refine (lensInnerMap_contDiffOn hε0).continuousOn.comp_continuous hsc fun z => ?_
    have hn : ‖r_cut • (z.1 : Euc 2)‖ = r_cut := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [r_cut]; nlinarith [hε0, hε_32]),
        norm_eq_one_of_boundaryS1 z, mul_one]
    have h0 : |(r_cut • (z.1 : Euc 2)) 0| ≤ r_cut :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_cut • (z.1 : Euc 2)) (0 : Fin 2)) hn.le
    change (r_cut • (z.1 : Euc 2)) 0 ^ 2 < 1 + ε ^ 2
    rw [← sq_abs]
    have hr_lt1 : r_cut < 1 := by dsimp [r_cut]; nlinarith [hε0]
    have h0_lt1 : |(r_cut • (z.1 : Euc 2)) 0| < 1 := lt_of_le_of_lt h0 hr_lt1
    nlinarith only [h0_lt1, abs_nonneg ((r_cut • (z.1 : Euc 2)) 0), hε0]
  let h2d : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • q_in p.2 + (p.1 : ℝ) • close3ParabLensBdryParam p.2
  have hh2d_cont : Continuous h2d :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hqin_cont.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (close3ParabLensBdryParam_continuous.comp continuous_snd))
  let h4d : unitInterval × BoundaryS1 → Euc4 := fun p =>
    WithLp.toLp 2 ![(0 : ℝ), h2d p 0, h2d p 1, 0]
  have hh4d_mem : ∀ p : unitInterval × BoundaryS1, h4d p ∈ Metric.thickening ρ_c parabLensBdry4D := by
    intro p
    let q_b := close3ParabLensBdryParam p.2
    have hqb_mem := close3ParabLensBdryParam_mem p.2
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), q_b 0, q_b 1, 0],
      ⟨rfl, rfl, hqb_mem.1, hqb_mem.2⟩, ?_⟩
    have hdist4 : dist (h4d p) (WithLp.toLp 2 ![(0 : ℝ), q_b 0, q_b 1, 0]) = dist (h2d p) q_b := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖h4d p - WithLp.toLp 2 ![(0 : ℝ), q_b 0, q_b 1, 0]‖ ^ 2 = ‖h2d p - q_b‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [h4d]
      nlinarith [norm_nonneg (h4d p - WithLp.toLp 2 ![(0 : ℝ), q_b 0, q_b 1, 0]), norm_nonneg (h2d p - q_b)]
    rw [hdist4, dist_eq_norm]
    have hsub : h2d p - q_b = (1 - (p.1 : ℝ)) • (q_in p.2 - q_b) := by
      dsimp only [h2d, q_b]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.1.2.2)]
    have hlt := close3_dist_lensInnerMap_bdryParam_lt hε0 hε_32 p.2
    rw [dist_eq_norm] at hlt
    have h1mt : 1 - (p.1 : ℝ) ≤ 1 := by linarith [p.1.2.1]
    have h1 := mul_le_mul_of_nonneg_right h1mt (norm_nonneg (q_in p.2 - q_b))
    rw [one_mul] at h1
    linarith [h1, hlt, hε_rho]
  let H_hom : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Φ_col (h4d p), hΦ_sm.continuousOn.comp_continuous
      (euc2_core_to_euc4_contDiff.continuous.comp hh2d_cont) hh4d_mem⟩
  let γ_cut : C(BoundaryS1, M) :=
    ⟨fun z => H_hom (0, z), H_hom.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hH0 : ∀ z : BoundaryS1, H_hom (0, z) = γ_cut z := fun _ => rfl
  have hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_bdry (boundaryS1ToD2 z) := fun z => by
    rw [hDbdry_bdy z]
    change Φ_col (h4d (1, z)) = _
    congr 1; ext i; fin_cases i <;> simp [h4d, h2d]
  obtain ⟨D_in, hDin_bdy0, hDin_cases⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_bdry γ_cut H_hom hH0 hH1
  have hDin_bdy : ∀ z : BoundaryS1, D_in (boundaryS1ToD2 z) =
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε ((1 - ε ^ 2 / 2) • (z.1 : Euc 2)) 0,
        lensInnerMap ε ((1 - ε ^ 2 / 2) • (z.1 : Euc 2)) 1, 0]) := fun z => by
    rw [hDin_bdy0 z]
    change Φ_col (h4d (0, z)) = _
    congr 1; ext i; fin_cases i <;> simp [h4d, h2d, q_in, r_cut]
  have hH_sub_col : Set.range H_hom ⊆ Φ_col '' Metric.thickening ρ_c parabLensBdry4D := by
    rintro _ ⟨p, rfl⟩; exact ⟨h4d p, hh4d_mem p, rfl⟩
  have hDin_disj_K : Disjoint (Set.range D_in) K_fill := by
    rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hK
    rcases hDin_cases w with hD | hH
    · exact Set.disjoint_left.mp hDbdry_disj hD hK
    · exact Set.disjoint_left.mp hΦ_disj_K (hH_sub_col hH) hK
  have hDin_small : HasControlDiameter r δ_fill (Set.range D_in) := by
    let z0 : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
    let p_anc : M := D_bdry (boundaryS1ToD2 z0)
    have hp_D : p_anc ∈ Set.range D_bdry := ⟨boundaryS1ToD2 z0, rfl⟩
    have hp_H : p_anc ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D :=
      hH_sub_col ⟨(1, z0), hH1 z0⟩
    refine hasControlDiameter_of_chain (N := 2) (by omega) fun x hx y hy => ?_
    have hhop : ∀ u ∈ Set.range D_in,
        dist (r u) (r p_anc) < δ_bdry (r u) ∧ dist (r p_anc) (r u) < δ_bdry (r p_anc) := by
      rintro _ ⟨w, rfl⟩
      rcases hDin_cases w with hD | hH
      · exact ⟨hDbdry_small _ hD _ hp_D, hDbdry_small _ hp_D _ hD⟩
      · exact ⟨lt_of_lt_of_le (hΦ_small _ (hH_sub_col hH) _ hp_H) (hδ_loop_bdry _),
               lt_of_lt_of_le (hΦ_small _ hp_H _ (hH_sub_col hH)) (hδ_loop_bdry _)⟩
    obtain ⟨hx1, _⟩ := hhop x hx
    obtain ⟨_, hy2⟩ := hhop y hy
    refine ⟨![x, p_anc, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact lt_of_lt_of_le hx1 (hδ_bdry_fill (r x))
    · exact lt_of_lt_of_le hy2 (hδ_bdry_fill (r p_anc))
  exact exists_close3_framed_whitney_disc_of_cut_fill hr hδ_loop_fill hδ_chain1 hδ_chain2 hK_fill
    hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_small hΦ_disj_K hsurf_sm hP_fin hKc_cpt hcurve_sm
    D_in hDin_bdy hDin_disj_K hDin_small

end Close3WhitneyFromFill

#print axioms exists_close3_framed_whitney_disc_of_cut_fill
#print axioms exists_close3_framed_whitney_disc_of_bdry_fill

end Poincare4DModern.Core
