import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusClose3_04A_CapMoveAndPushOff
import Poincare4DModern.Core.BKKPR15_16Stage3TriplePointsAvoiding4D

/-!
# AGY #31 — Frontier #3 Direct Stage-1 + Master Closer:
Module `04B`: Embedded Whitney Discs & Contractible-Thickening Loop Fillings
(`BKKPR15_16Stage4_SwarmTorusClose3_04B_EmbedWhitney`)

Provides the two foundational engines for single-step Casson cap separation with exact
`SwarmFilledPairing` transfer:

1. **Section 1 (`ContractibleThickeningFill`)**:
   - `close3_convex_thickening_parabLens4D`: proves `Metric.thickening r parabLens4D` is convex
     and contains `0`.
   - `close3_fill_loop_in_embedded_thickening`: for ANY `Ψ : Euc4 → M` smooth, injective, with
     bijective `fderiv` on `Metric.thickening r_W parabLens4D`, produces an explicit continuous
     filling disc `D : C(ClosedD2, M)` inside `Ψ '' Metric.thickening r_W parabLens4D` for EVERY
     loop `γ : C(BoundaryS1, M)` with `Set.range γ ⊆ Ψ '' Metric.thickening r_W parabLens4D`.
   - `close3_fill_whitneySegLoop_of_homotopy`: transports any `whitneySegLoop` filling disc along
     a continuous homotopy fixing the two intersection points.
   - `close3_fill_whitneySegLoop_in_patch_and_ball` and `close3_fill_whitneySegLoop_self_in_patch`:
     construct explicit filling discs for all newly created balanced pairs (`A₀' ∩ A_ext` inside
     a tiny convex ball `B_k` and `A₀' ∩ A₀'` inside `φ_A '' P_G`) inside
     `A₀'.disc.core '' ball 0 (1/2) ∪ Ψ '' Metric.thickening r_W parabLens4D`.

2. **Section 2 (`EmbedWhitneyDisc`)**:
   - `close3_push_one_self_dp_to_lower`: pushes one transverse interior self-double point
     `(a_r, b_r)` of a triple-point-free `FramedWhitneyDiscOnCollar4D` down across `parabSheetF`
     by lifting `fig15_9_diffeo_4d`, strictly reducing the number of self-double points while
     preserving all `K_avoid` (all `𝒜`-caps, `K_fill`, `parabSheetG`, `P_keep`, foreign `ℬ`-caps)
     and creating ONLY 2 isolated transverse hits on `parabSheetF` at `|q 1| = σ * fingerRoot > 0`.
   - `close3_make_whitney_disc_embedded`: eliminates any triple points via hot
     `eliminate_whitney_triple_points_avoiding_4d`, iterates `close3_push_one_self_dp_to_lower`
     across all self-double points, and shrinks `r_W` via
     `exists_thickening_injOn_of_compact_injOn_immersion` to emit a literal
     `W_emb : FramedWhitneyDiscOnCollar4D` whose 4D thickening `W_emb.Ψ_W` is **100% injective**
     (an embedded contractible 4-ball in `M \ K_fill`)!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Convexity of `thickening r parabLens4D` & Contractible Loop Fillings -/

section ContractibleThickeningFill

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma close3_convex_parabLens4D : Convex ℝ parabLens4D := by
  intro x hx y hy a b ha hb hab
  have hx0 : x 0 = 0 := hx.1
  have hx3 : x 3 = 0 := hx.2.1
  have hx1 : |x 1| ≤ 1 := hx.2.2.1
  have hx_lo : x 1 ^ 2 - 1 ≤ x 2 := hx.2.2.2.1
  have hx_hi : x 2 ≤ 1 - x 1 ^ 2 := hx.2.2.2.2
  have hy0 : y 0 = 0 := hy.1
  have hy3 : y 3 = 0 := hy.2.1
  have hy1 : |y 1| ≤ 1 := hy.2.2.1
  have hy_lo : y 1 ^ 2 - 1 ≤ y 2 := hy.2.2.2.1
  have hy_hi : y 2 ≤ 1 - y 1 ^ 2 := hy.2.2.2.2
  have hsq_conv : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
    have hdiff : (a * x 1 ^ 2 + b * y 1 ^ 2) - (a * x 1 + b * y 1) ^ 2 =
        a * b * (x 1 - y 1) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    have hnn : 0 ≤ a * b * (x 1 - y 1) ^ 2 := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hx0, hy0]
  · simp [hx3, hy3]
  · change |a * x 1 + b * y 1| ≤ 1
    calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by nlinarith
      _ = 1 := by linarith
  · change (a * x 1 + b * y 1) ^ 2 - 1 ≤ a * x 2 + b * y 2
    nlinarith
  · change a * x 2 + b * y 2 ≤ 1 - (a * x 1 + b * y 1) ^ 2
    nlinarith

lemma close3_convex_thickening_parabLens4D {r : ℝ} :
    Convex ℝ (Metric.thickening r parabLens4D) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨px, hpx, hdx⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨py, hpy, hdy⟩ := Metric.mem_thickening_iff.mp hy
  refine Metric.mem_thickening_iff.mpr ⟨a • px + b • py, close3_convex_parabLens4D hpx hpy ha hb hab, ?_⟩
  rw [dist_eq_norm] at hdx hdy ⊢
  have hsub : (a • x + b • y) - (a • px + b • py) = a • (x - px) + b • (y - py) := by
    ext i; simp; ring
  rw [hsub]
  calc ‖a • (x - px) + b • (y - py)‖
      ≤ ‖a • (x - px)‖ + ‖b • (y - py)‖ := norm_add_le _ _
    _ = a * ‖x - px‖ + b * ‖y - py‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * r + b * r := by
        by_cases ha0 : a = 0
        · rw [ha0] at hab ⊢; have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
        · nlinarith [lt_of_le_of_ne ha (Ne.symm ha0)]
    _ = r := by rw [← add_mul, hab, one_mul]

lemma close3_zero_mem_thickening_parabLens4D {r : ℝ} (hr : 0 < r) :
    (0 : Euc4) ∈ Metric.thickening r parabLens4D :=
  Metric.self_subset_thickening hr parabLens4D ⟨rfl, rfl, by simp, by norm_num, by norm_num⟩

/-- **Contractible Filling Inside an Embedded Whitney 4-Ball (`close3_fill_loop_in_embedded_thickening`)**:
Given a smooth regular embedding `Ψ` of `U = Metric.thickening r_W parabLens4D` into `M`, EVERY
continuous loop `γ : C(BoundaryS1, M)` lying in `Ψ '' U` bounds an explicit continuous filling disc
`D : C(ClosedD2, M)` with `Set.range D ⊆ Ψ '' U`! -/
theorem close3_fill_loop_in_embedded_thickening
    {r_W : ℝ} (hrW : 0 < r_W) {Ψ : Euc4 → M}
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (Metric.thickening r_W parabLens4D))
    (hΨ_inj : Set.InjOn Ψ (Metric.thickening r_W parabLens4D))
    (hΨ_bij : ∀ z ∈ Metric.thickening r_W parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z))
    (γ : C(BoundaryS1, M))
    (hγ_sub : Set.range γ ⊆ Ψ '' Metric.thickening r_W parabLens4D) :
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z) ∧
      Set.range D ⊆ Ψ '' Metric.thickening r_W parabLens4D := by
  classical
  let U : Set Euc4 := Metric.thickening r_W parabLens4D
  obtain ⟨e, -, he_src, he_tgt, -, he_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_thickening hΨ_sm hΨ_inj hΨ_bij
  have hγ_src : ∀ z : BoundaryS1, γ z ∈ e.source := fun z => he_src ▸ hγ_sub ⟨z, rfl⟩
  let γ_e : BoundaryS1 → Euc4 := fun z => e (γ z)
  have hγe_cont : Continuous γ_e := e.continuousOn.comp_continuous γ.continuous hγ_src
  have hγe_mem : ∀ z : BoundaryS1, γ_e z ∈ U := fun z => by
    change γ_e z ∈ Metric.thickening r_W parabLens4D
    rw [← he_tgt]; exact e.map_source (hγ_src z)
  have hΨ_γe : ∀ z : BoundaryS1, Ψ (γ_e z) = γ z := fun z => by
    obtain ⟨w, hw, hweq⟩ := hγ_sub ⟨z, rfl⟩
    dsimp only [γ_e]
    rw [← hweq, he_apply w hw]
  -- Straight-line cone to `0 ∈ U` in `Euc4`:
  let D_e : ClosedD2 → Euc4 := fun w =>
    if h : (w : Euc 2) = 0 then 0
    else ‖(w : Euc 2)‖ • γ_e ⟨‖(w : Euc 2)‖⁻¹ • (w : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  have hDe_mem : ∀ w : ClosedD2, D_e w ∈ U := fun w => by
    dsimp only [D_e]
    split_ifs with h0
    · exact close3_zero_mem_thickening_parabLens4D hrW
    · have hn0 : 0 ≤ ‖(w : Euc 2)‖ := norm_nonneg _
      have hn1 : ‖(w : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      have hn1' : 0 ≤ 1 - ‖(w : Euc 2)‖ := by linarith
      have hconv := close3_convex_thickening_parabLens4D
        (hγe_mem ⟨‖(w : Euc 2)‖⁻¹ • (w : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]⟩)
        (close3_zero_mem_thickening_parabLens4D hrW) hn0 hn1' (by ring)
      simpa only [smul_zero, add_zero] using hconv
  have hDe_cont : Continuous D_e := by
    let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z : BoundaryS1, ‖γ_e z‖ ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_univ.image (continuous_norm.comp hγe_cont)).isBounded.subset_closedBall (0 : ℝ)
      exact ⟨max C 1, fun z => by
        have h1 : ‖γ_e z‖ ∈ Metric.closedBall (0 : ℝ) C := hC ⟨z, Set.mem_univ _, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)⟩
    have hCpos : 0 < max C 1 := lt_of_lt_of_le (by norm_num) (le_max_right C 1)
    rw [continuous_iff_continuousAt]
    intro w₀
    by_cases hw0 : (w₀ : Euc 2) = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / max C 1, div_pos hε hCpos, fun w hw => ?_⟩
      have hde0 : D_e w₀ = 0 := by dsimp only [D_e]; rw [dite_eq_left hw0]
      rw [hde0, dist_zero_right]
      have hwn : ‖(w : Euc 2)‖ < ε / max C 1 := by
        simpa [Subtype.dist_eq, hw0, dist_zero_right] using hw
      dsimp only [D_e]
      split_ifs with h0
      · simpa only [norm_zero] using hε
      · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        have hle := hC ⟨‖(w : Euc 2)‖⁻¹ • (w : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]⟩
        have hle' : ‖γ_e _‖ ≤ max C 1 := hle.trans (le_max_left _ _)
        calc ‖(w : Euc 2)‖ * ‖γ_e _‖ ≤ ‖(w : Euc 2)‖ * max C 1 :=
              mul_le_mul_of_nonneg_left hle' (norm_nonneg _)
          _ < (ε / max C 1) * max C 1 := mul_lt_mul_of_pos_right hwn hCpos
          _ = ε := div_mul_cancel₀ ε hCpos.ne'
    · let O : Set ClosedD2 := {w : ClosedD2 | (w : Euc 2) ≠ 0}
      have hOo : IsOpen O := isOpen_ne.preimage continuous_subtype_val
      have hOn : ContinuousOn D_e O := by
        have h1 : ContinuousOn (fun w : ClosedD2 => ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)) O :=
          ((continuous_norm.comp continuous_subtype_val).continuousOn.inv₀
            (fun w hw => norm_ne_zero_iff.mpr hw)).smul continuous_subtype_val.continuousOn
        have hsub : ContinuousOn (fun w : ClosedD2 =>
            (⟨if h : (w : Euc 2) = 0 then (EuclideanSpace.single 0 (1 : ℝ)) else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2), by
              split_ifs with h0
              · rw [mem_sphere_zero_iff_norm]; simp
              · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
                  inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]⟩ : BoundaryS1)) O := by
          rw [continuousOn_iff_continuous_domRestrict]
          have h1' : ContinuousOn (fun w : ClosedD2 =>
              if h : (w : Euc 2) = 0 then (EuclideanSpace.single 0 (1 : ℝ)) else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)) O :=
            h1.congr fun w hw => by have hw' : (w : Euc 2) ≠ 0 := hw; rw [dite_eq_right hw']
          exact (continuousOn_iff_continuous_domRestrict.mp h1').subtype_mk _
        refine ((continuous_norm.comp continuous_subtype_val).continuousOn.smul
          (hγe_cont.comp_continuousOn hsub)).congr fun w hw => ?_
        have hw' : (w : Euc 2) ≠ 0 := hw
        change D_e w = ‖(w : Euc 2)‖ • γ_e _
        dsimp only [D_e]
        rw [dite_eq_right hw']
        congr 2; apply Subtype.ext; dsimp only; rw [dite_eq_right hw']
      exact hOn.continuousAt (hOo.mem_nhds hw0)
  let D : C(ClosedD2, M) := ⟨fun w => Ψ (D_e w), hΨ_sm.continuousOn.comp_continuous hDe_cont hDe_mem⟩
  refine ⟨D, fun z => ?_, ?_⟩
  · have hz_norm : ‖(z.1 : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hz_ne : (z.1 : Euc 2) ≠ 0 := fun h => by rw [h, norm_zero] at hz_norm; norm_num at hz_norm
    have hDe_z : D_e (boundaryS1ToD2 z) = γ_e z := by
      dsimp only [D_e, boundaryS1ToD2]
      rw [dite_eq_right hz_ne]
      have hzeq : (⟨‖(z.1 : Euc 2)‖⁻¹ • (z.1 : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]⟩ : BoundaryS1) = z := by
        apply Subtype.ext; simp [hz_norm]
      rw [hzeq, hz_norm, one_smul]
    change Ψ (D_e (boundaryS1ToD2 z)) = γ z
    rw [hDe_z]
    exact hΨ_γe z
  · rintro _ ⟨w, rfl⟩
    exact ⟨D_e w, hDe_mem w, rfl⟩

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Transport of a `whitneySegLoop` Filling Along a Homotopy of the First Map
(`close3_fill_whitneySegLoop_of_homotopy`)**:
Given a continuous homotopy `H : unitInterval × ClosedD2 → M` from `f₀` to `f₁` fixing `x_pos, x_neg`
and a filling disc `D₀` of `whitneySegLoop f₀ g x_pos x_neg y_pos y_neg`, produces a filling disc
`D₁` of `whitneySegLoop f₁ g x_pos x_neg y_pos y_neg` with `Set.range D₁ ⊆ Set.range D₀ ∪ Set.range H`! -/
theorem close3_fill_whitneySegLoop_of_homotopy
    {f₀ f₁ g : C(ClosedD2, M)} {x_pos x_neg y_pos y_neg : ClosedD2}
    (hmeet0_pos : f₀ x_pos = g y_pos) (hmeet0_neg : f₀ x_neg = g y_neg)
    (hmeet1_pos : f₁ x_pos = g y_pos) (hmeet1_neg : f₁ x_neg = g y_neg)
    (H : C(unitInterval × ClosedD2, M))
    (hH0 : ∀ u, H (0, u) = f₀ u) (hH1 : ∀ u, H (1, u) = f₁ u)
    (hH_pos : ∀ s : unitInterval, H (s, x_pos) = g y_pos)
    (hH_neg : ∀ s : unitInterval, H (s, x_neg) = g y_neg)
    (D₀ : C(ClosedD2, M))
    (hD0_bdy : ∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) =
      whitneySegLoop f₀ g x_pos x_neg y_pos y_neg hmeet0_pos hmeet0_neg z) :
    ∃ D₁ : C(ClosedD2, M),
      (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) =
        whitneySegLoop f₁ g x_pos x_neg y_pos y_neg hmeet1_pos hmeet1_neg z) ∧
      Set.range D₁ ⊆ Set.range D₀ ∪ Set.range H ∪ Set.range g := by
  classical
  let γ₁ : C(BoundaryS1, M) := whitneySegLoop f₁ g x_pos x_neg y_pos y_neg hmeet1_pos hmeet1_neg
  let H_loop_fun : unitInterval × BoundaryS1 → M := fun p =>
    let s : unitInterval := p.1
    let z : BoundaryS1 := p.2
    let t : ℝ := (1 - (z.1 : Euc 2) 0) / 2
    have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [(abs_le.mp hx0).2]
    have ht1 : t ≤ 1 := by dsimp [t]; linarith [(abs_le.mp hx0).1]
    if 0 ≤ (z.1 : Euc 2) 1 then
      H (⟨1 - (s : ℝ), ⟨by linarith [s.2.2], by linarith [s.2.1]⟩⟩, closedD2Seg x_pos x_neg t ht0 ht1)
    else
      g (closedD2Seg y_pos y_neg t ht0 ht1)
  have hHloop_cont : Continuous H_loop_fun := by
    let S₁ : Set (unitInterval × BoundaryS1) := {p | 0 ≤ (p.2.1 : Euc 2) 1}
    let S₂ : Set (unitInterval × BoundaryS1) := {p | (p.2.1 : Euc 2) 1 ≤ 0}
    have hz0_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hz1_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have ht_c : Continuous (fun p : unitInterval × BoundaryS1 => (1 - (p.2.1 : Euc 2) 0) / 2) :=
      (continuous_const.sub hz0_c).div_const 2
    have hS₁ : IsClosed S₁ := isClosed_le continuous_const hz1_c
    have hS₂ : IsClosed S₂ := isClosed_le hz1_c continuous_const
    have h1ms : Continuous (fun p : unitInterval × BoundaryS1 =>
        (⟨1 - (p.1 : ℝ), ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩⟩ : unitInterval)) :=
      Continuous.subtype_mk (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) _
    have hsegX : Continuous (fun p : unitInterval × BoundaryS1 =>
        closedD2Seg x_pos x_neg ((1 - (p.2.1 : Euc 2) 0) / 2)
          (by
            have hx0 : |(p.2.1 : Euc 2) 0| ≤ 1 := by
              simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 p.2] using
                PiLp.norm_apply_le (p.2.1 : Euc 2) (0 : Fin 2)
            linarith [(abs_le.mp hx0).2])
          (by
            have hx0 : |(p.2.1 : Euc 2) 0| ≤ 1 := by
              simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 p.2] using
                PiLp.norm_apply_le (p.2.1 : Euc 2) (0 : Fin 2)
            linarith [(abs_le.mp hx0).1])) :=
      Continuous.subtype_mk
        (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const)) _
    have hsegY : Continuous (fun p : unitInterval × BoundaryS1 =>
        closedD2Seg y_pos y_neg ((1 - (p.2.1 : Euc 2) 0) / 2)
          (by
            have hx0 : |(p.2.1 : Euc 2) 0| ≤ 1 := by
              simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 p.2] using
                PiLp.norm_apply_le (p.2.1 : Euc 2) (0 : Fin 2)
            linarith [(abs_le.mp hx0).2])
          (by
            have hx0 : |(p.2.1 : Euc 2) 0| ≤ 1 := by
              simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 p.2] using
                PiLp.norm_apply_le (p.2.1 : Euc 2) (0 : Fin 2)
            linarith [(abs_le.mp hx0).1])) :=
      Continuous.subtype_mk
        (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const)) _
    have htop_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        H (⟨1 - (p.1 : ℝ), ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩⟩,
          closedD2Seg x_pos x_neg ((1 - (p.2.1 : Euc 2) 0) / 2) _ _)) :=
      H.continuous.comp (h1ms.prodMk hsegX)
    have hbot_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        g (closedD2Seg y_pos y_neg ((1 - (p.2.1 : Euc 2) 0) / 2) _ _)) :=
      g.continuous.comp hsegY
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
    · exact htop_c.continuousOn.congr fun p hp => by
        dsimp only [H_loop_fun]; have hp' : 0 ≤ (p.2.1 : Euc 2) 1 := hp; rw [ite_eq_left hp']
    · exact hbot_c.continuousOn.congr fun p hp => by
        dsimp only [H_loop_fun]
        by_cases h1 : 0 ≤ (p.2.1 : Euc 2) 1
        · rw [ite_eq_left h1]
          have hz1_0 : (p.2.1 : Euc 2) 1 = 0 := le_antisymm hp h1
          have hsq : (p.2.1 : Euc 2) 0 ^ 2 + (p.2.1 : Euc 2) 1 ^ 2 = 1 := by
            have hn := norm_eq_one_of_boundaryS1 p.2
            have h2 : ‖(p.2.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
            simpa [Real.norm_eq_abs, sq_abs] using h2
          rw [hz1_0] at hsq
          have h0sq : (p.2.1 : Euc 2) 0 ^ 2 = 1 := by linarith
          have ht0_p : 0 ≤ (1 - (p.2.1 : Euc 2) 0) / 2 := by
            have hx0 : |(p.2.1 : Euc 2) 0| ≤ 1 := by
              simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 p.2] using
                PiLp.norm_apply_le (p.2.1 : Euc 2) (0 : Fin 2)
            linarith [(abs_le.mp hx0).2]
          have ht1_p : (1 - (p.2.1 : Euc 2) 0) / 2 ≤ 1 := by
            have hx0 : |(p.2.1 : Euc 2) 0| ≤ 1 := by
              simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 p.2] using
                PiLp.norm_apply_le (p.2.1 : Euc 2) (0 : Fin 2)
            linarith [(abs_le.mp hx0).1]
          rcases sq_eq_one_iff.mp h0sq with hx1 | hx1
          · have hseg1 : closedD2Seg x_pos x_neg ((1 - (p.2.1 : Euc 2) 0) / 2) ht0_p ht1_p = x_pos := by
              apply Subtype.ext; simp [closedD2Seg, hx1]
            have hseg2 : closedD2Seg y_pos y_neg ((1 - (p.2.1 : Euc 2) 0) / 2) ht0_p ht1_p = y_pos := by
              apply Subtype.ext; simp [closedD2Seg, hx1]
            rw [hseg1, hseg2]; exact hH_pos _
          · have hseg1 : closedD2Seg x_pos x_neg ((1 - (p.2.1 : Euc 2) 0) / 2) ht0_p ht1_p = x_neg := by
              apply Subtype.ext; simp [closedD2Seg, hx1]
            have hseg2 : closedD2Seg y_pos y_neg ((1 - (p.2.1 : Euc 2) 0) / 2) ht0_p ht1_p = y_neg := by
              apply Subtype.ext; simp [closedD2Seg, hx1]
            rw [hseg1, hseg2]; exact hH_neg _
        · rw [ite_eq_right h1]
  let H_loop : C(unitInterval × BoundaryS1, M) := ⟨H_loop_fun, hHloop_cont⟩
  have hHL0 : ∀ z : BoundaryS1, H_loop (0, z) = γ₁ z := fun z => by
    change H_loop_fun (0, z) = _
    dsimp only [H_loop_fun, γ₁, whitneySegLoop, ContinuousMap.coe_mk]
    split_ifs with hz1
    · have ht1 : (⟨1 - ((0 : unitInterval) : ℝ), ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = 1 :=
        Subtype.ext (by norm_num)
      rw [ht1]; exact hH1 _
    · rfl
  have hHL1 : ∀ z : BoundaryS1, H_loop (1, z) = D₀ (boundaryS1ToD2 z) := fun z => by
    rw [hD0_bdy z]
    change H_loop_fun (1, z) = _
    dsimp only [H_loop_fun, whitneySegLoop, ContinuousMap.coe_mk]
    split_ifs with hz1
    · have ht0 : (⟨1 - ((1 : unitInterval) : ℝ), ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = 0 :=
        Subtype.ext (by norm_num)
      rw [ht0]; exact hH0 _
    · rfl
  obtain ⟨D₁, hD1_bdy, hD1_sub⟩ := swarm_glue_disc_and_boundary_homotopy D₀ γ₁ H_loop hHL0 hHL1
  refine ⟨D₁, hD1_bdy, ?_⟩
  rintro _ ⟨w, rfl⟩
  rcases hD1_sub w with h1 | h2
  · exact Or.inl (Or.inl h1)
  · rcases h2 with ⟨⟨s, z⟩, hEq⟩
    rw [← hEq]
    change H_loop_fun (s, z) ∈ _
    dsimp only [H_loop_fun]
    split_ifs
    · exact Or.inl (Or.inr ⟨(_, _), rfl⟩)
    · exact Or.inr ⟨_, rfl⟩

set_option maxHeartbeats 800000 in
/-- **Filling of a Newly Created `A₀' ∩ g` Pair Inside `φ_A '' P_G` and a Convex Ball `B_k`
(`close3_fill_whitneySegLoop_in_patch_and_ball`)**:
When `p₁, p₂ ∈ P_G` (convex rectangle), `φ_A '' P_G ⊆ ball 0 (1/2)`, `f (φ_A p) ∈ Ψ '' U` on `P_G`,
and `g '' [y₁, y₂] ⊆ Ψ '' U` (where `Ψ` embeds `U = Metric.thickening r_W parabLens4D`), builds an
explicit filling disc `D : C(ClosedD2, M)` of `whitneySegLoop f g (φ_A p₁) (φ_A p₂) y₁ y₂` with
`Set.range D ⊆ (f '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) ∪ Ψ '' U`! -/
theorem close3_fill_whitneySegLoop_in_patch_and_ball
    {r_W : ℝ} (hrW : 0 < r_W) {Ψ : Euc4 → M}
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (Metric.thickening r_W parabLens4D))
    (hΨ_inj : Set.InjOn Ψ (Metric.thickening r_W parabLens4D))
    (hΨ_bij : ∀ z ∈ Metric.thickening r_W parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z))
    {f g : C(ClosedD2, M)} (φ_A : Euc 2 ≃ₜ Euc 2)
    {P_G : Set (Euc 2)} (hPG_conv : Convex ℝ P_G)
    (hPG_half : φ_A '' P_G ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    {p₁ p₂ : Euc 2} (hp₁ : p₁ ∈ P_G) (hp₂ : p₂ ∈ P_G)
    {x₁ x₂ y₁ y₂ : ClosedD2} (hx₁ : x₁.1 = φ_A p₁) (hx₂ : x₂.1 = φ_A p₂)
    (hmeet₁ : f x₁ = g y₁) (hmeet₂ : f x₂ = g y₂)
    (hf_in : ∀ p ∈ P_G, ∀ h : ‖φ_A p‖ ≤ 1,
      f ⟨φ_A p, mem_closedBall_zero_iff.mpr h⟩ ∈ Ψ '' Metric.thickening r_W parabLens4D)
    (hg_seg : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      g (closedD2Seg y₁ y₂ t ht0 ht1) ∈ Ψ '' Metric.thickening r_W parabLens4D) :
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop f g x₁ x₂ y₁ y₂ hmeet₁ hmeet₂ z) ∧
      Set.range D ⊆ (f '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) ∪
        (Ψ '' Metric.thickening r_W parabLens4D) := by
  classical
  let U : Set Euc4 := Metric.thickening r_W parabLens4D
  have hseg_PG : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → (1 - t) • p₁ + t • p₂ ∈ P_G := fun t ht0 ht1 =>
    hPG_conv hp₁ hp₂ (by linarith) ht0 (by ring)
  have hφ_half : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ‖φ_A ((1 - t) • p₁ + t • p₂)‖ < 1 / 2 := fun t ht0 ht1 =>
    mem_ball_zero_iff.mp (hPG_half ⟨_, hseg_PG t ht0 ht1, rfl⟩)
  have hx1_half : ‖(x₁ : Euc 2)‖ < 1 / 2 := hx₁ ▸ mem_ball_zero_iff.mp (hPG_half ⟨p₁, hp₁, rfl⟩)
  have hx2_half : ‖(x₂ : Euc 2)‖ < 1 / 2 := hx₂ ▸ mem_ball_zero_iff.mp (hPG_half ⟨p₂, hp₂, rfl⟩)
  have hconv_half : ∀ (s a b : ℝ), 0 ≤ s → s ≤ 1 → a < 1 / 2 → b < 1 / 2 →
      (1 - s) * a + s * b < 1 / 2 := fun s a b hs0 hs1 ha hb => by
    by_cases hs : s = 0
    · rw [hs]; linarith
    · nlinarith [lt_of_le_of_ne hs0 (Ne.symm hs)]
  -- Build loop `γ_strip` inside `Ψ '' U` using strip segment `(1 - t) • p₁ + t • p₂` on `f`:
  let γ_strip_fun : BoundaryS1 → M := fun z =>
    let t : ℝ := (1 - (z.1 : Euc 2) 0) / 2
    have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [(abs_le.mp hx0).2]
    have ht1 : t ≤ 1 := by dsimp [t]; linarith [(abs_le.mp hx0).1]
    if 0 ≤ (z.1 : Euc 2) 1 then
      f ⟨φ_A ((1 - t) • p₁ + t • p₂), mem_closedBall_zero_iff.mpr (by linarith [hφ_half t ht0 ht1])⟩
    else
      g (closedD2Seg y₁ y₂ t ht0 ht1)
  have hγs_cont : Continuous γ_strip_fun := by
    let S₁ : Set BoundaryS1 := {z | 0 ≤ (z.1 : Euc 2) 1}
    let S₂ : Set BoundaryS1 := {z | (z.1 : Euc 2) 1 ≤ 0}
    have hz0_c : Continuous (fun z : BoundaryS1 => (z.1 : Euc 2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
    have hz1_c : Continuous (fun z : BoundaryS1 => (z.1 : Euc 2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
    have ht_c : Continuous (fun z : BoundaryS1 => (1 - (z.1 : Euc 2) 0) / 2) :=
      (continuous_const.sub hz0_c).div_const 2
    have hS₁ : IsClosed S₁ := isClosed_le continuous_const hz1_c
    have hS₂ : IsClosed S₂ := isClosed_le hz1_c continuous_const
    have htop_c : Continuous (fun z : BoundaryS1 =>
        f ⟨φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ + ((1 - (z.1 : Euc 2) 0) / 2) • p₂), by
          have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
            simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
          have hlt := hφ_half ((1 - (z.1 : Euc 2) 0) / 2)
            (by linarith [(abs_le.mp hx0).2]) (by linarith [(abs_le.mp hx0).1])
          exact mem_closedBall_zero_iff.mpr (by linarith)⟩) :=
      f.continuous.comp (Continuous.subtype_mk
        (φ_A.continuous.comp (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const))) _)
    have hbot_c : Continuous (fun z : BoundaryS1 =>
        g (closedD2Seg y₁ y₂ ((1 - (z.1 : Euc 2) 0) / 2)
          (by
            have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
              simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
            linarith [(abs_le.mp hx0).2])
          (by
            have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
              simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
            linarith [(abs_le.mp hx0).1]))) :=
      g.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const)) _)
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext z; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
    · exact htop_c.continuousOn.congr fun z hz => by
        dsimp only [γ_strip_fun]; have hz' : 0 ≤ (z.1 : Euc 2) 1 := hz; rw [ite_eq_left hz']
    · exact hbot_c.continuousOn.congr fun z hz => by
        dsimp only [γ_strip_fun]
        by_cases h1 : 0 ≤ (z.1 : Euc 2) 1
        · rw [ite_eq_left h1]
          have hz1_0 : (z.1 : Euc 2) 1 = 0 := le_antisymm hz h1
          have hsq : (z.1 : Euc 2) 0 ^ 2 + (z.1 : Euc 2) 1 ^ 2 = 1 := by
            have hn := norm_eq_one_of_boundaryS1 z
            have h2 : ‖(z.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
            simpa [Real.norm_eq_abs, sq_abs] using h2
          rw [hz1_0] at hsq
          have h0sq : (z.1 : Euc 2) 0 ^ 2 = 1 := by linarith
          rcases sq_eq_one_iff.mp h0sq with hx1' | hx1'
          · have hf1 : ∀ h, (⟨φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ + ((1 - (z.1 : Euc 2) 0) / 2) • p₂), h⟩ : ClosedD2) = x₁ :=
              fun _ => Subtype.ext (by simp [hx1', hx₁])
            have hg1 : ∀ h0 h1, closedD2Seg y₁ y₂ ((1 - (z.1 : Euc 2) 0) / 2) h0 h1 = y₁ :=
              fun _ _ => Subtype.ext (by simp [closedD2Seg, hx1'])
            rw [hf1, hg1]; exact hmeet₁
          · have hf2 : ∀ h, (⟨φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ + ((1 - (z.1 : Euc 2) 0) / 2) • p₂), h⟩ : ClosedD2) = x₂ :=
              fun _ => Subtype.ext (by simp [hx1', hx₂])
            have hg2 : ∀ h0 h1, closedD2Seg y₁ y₂ ((1 - (z.1 : Euc 2) 0) / 2) h0 h1 = y₂ :=
              fun _ _ => Subtype.ext (by simp [closedD2Seg, hx1'])
            rw [hf2, hg2]; exact hmeet₂
        · rw [ite_eq_right h1]
  let γ_strip : C(BoundaryS1, M) := ⟨γ_strip_fun, hγs_cont⟩
  have hγs_sub : Set.range γ_strip ⊆ Ψ '' U := by
    rintro _ ⟨z, rfl⟩
    change γ_strip_fun z ∈ Ψ '' U
    dsimp only [γ_strip_fun]
    split_ifs
    · have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
        simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
      have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0).2]
      have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0).1]
      exact hf_in _ (hseg_PG ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1)
        (by linarith [hφ_half ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1])
    · exact hg_seg _ _ _
  obtain ⟨D_strip, hDs_bdy, hDs_sub⟩ :=
    close3_fill_loop_in_embedded_thickening hrW hΨ_sm hΨ_inj hΨ_bij γ_strip hγs_sub
  -- Linear homotopy in `ball 0 (1/2)` between straight segment `[x₁, x₂]` and strip segment `φ_A [p₁, p₂]`:
  have hlin_half : ∀ (s : unitInterval) (z : BoundaryS1),
      let t := (1 - (z.1 : Euc 2) 0) / 2
      ‖(1 - (s : ℝ)) • ((1 - t) • x₁.1 + t • x₂.1) +
        (s : ℝ) • φ_A ((1 - t) • p₁ + t • p₂)‖ < 1 / 2 := fun s z => by
    have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0).2]
    have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0).1]
    have h1 : ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • x₁.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x₂.1‖ < 1 / 2 := by
      calc _ ≤ ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • x₁.1‖ + ‖((1 - (z.1 : Euc 2) 0) / 2) • x₂.1‖ := norm_add_le _ _
        _ = (1 - (1 - (z.1 : Euc 2) 0) / 2) * ‖x₁.1‖ + ((1 - (z.1 : Euc 2) 0) / 2) * ‖x₂.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        _ < 1 / 2 := hconv_half _ _ _ ht0 ht1 hx1_half hx2_half
    have h2 : ‖φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ + ((1 - (z.1 : Euc 2) 0) / 2) • p₂)‖ < 1 / 2 :=
      hφ_half _ ht0 ht1
    calc _ ≤ ‖(1 - (s : ℝ)) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • x₁.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x₂.1)‖ +
          ‖(s : ℝ) • φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ + ((1 - (z.1 : Euc 2) 0) / 2) • p₂)‖ := norm_add_le _ _
      _ = (1 - (s : ℝ)) * ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • x₁.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x₂.1‖ +
          (s : ℝ) * ‖φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ + ((1 - (z.1 : Euc 2) 0) / 2) • p₂)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [s.2.2]), Real.norm_of_nonneg s.2.1]
      _ < 1 / 2 := hconv_half _ _ _ s.2.1 s.2.2 h1 h2
  let H_hom_fun : unitInterval × BoundaryS1 → M := fun p =>
    let s := p.1
    let z := p.2
    let t := (1 - (z.1 : Euc 2) 0) / 2
    have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    if 0 ≤ (z.1 : Euc 2) 1 then
      f ⟨(1 - (s : ℝ)) • ((1 - t) • x₁.1 + t • x₂.1) + (s : ℝ) • φ_A ((1 - t) • p₁ + t • p₂),
        mem_closedBall_zero_iff.mpr (by linarith [hlin_half s z])⟩
    else
      g (closedD2Seg y₁ y₂ t (by dsimp [t]; linarith [(abs_le.mp hx0).2]) (by dsimp [t]; linarith [(abs_le.mp hx0).1]))
  have hH_cont : Continuous H_hom_fun := by
    let S₁ : Set (unitInterval × BoundaryS1) := {p | 0 ≤ (p.2.1 : Euc 2) 1}
    let S₂ : Set (unitInterval × BoundaryS1) := {p | (p.2.1 : Euc 2) 1 ≤ 0}
    have hz0_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hz1_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hs_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ht_c : Continuous (fun p : unitInterval × BoundaryS1 => (1 - (p.2.1 : Euc 2) 0) / 2) :=
      (continuous_const.sub hz0_c).div_const 2
    have hS₁ : IsClosed S₁ := isClosed_le continuous_const hz1_c
    have hS₂ : IsClosed S₂ := isClosed_le hz1_c continuous_const
    have htop_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        f ⟨(1 - (p.1 : ℝ)) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • x₁.1 + ((1 - (p.2.1 : Euc 2) 0) / 2) • x₂.1) +
          (p.1 : ℝ) • φ_A ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • p₁ + ((1 - (p.2.1 : Euc 2) 0) / 2) • p₂),
          mem_closedBall_zero_iff.mpr (by linarith [hlin_half p.1 p.2])⟩) :=
      f.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub hs_c).smul
            (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const))).add
          (hs_c.smul (φ_A.continuous.comp
            (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const))))) _)
    have hbot_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        g (closedD2Seg y₁ y₂ ((1 - (p.2.1 : Euc 2) 0) / 2)
          (by
            have hx0 : |(p.2.1 : Euc 2) 0| ≤ 1 := by
              simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 p.2] using
                PiLp.norm_apply_le (p.2.1 : Euc 2) (0 : Fin 2)
            linarith [(abs_le.mp hx0).2])
          (by
            have hx0 : |(p.2.1 : Euc 2) 0| ≤ 1 := by
              simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 p.2] using
                PiLp.norm_apply_le (p.2.1 : Euc 2) (0 : Fin 2)
            linarith [(abs_le.mp hx0).1]))) :=
      g.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const)) _)
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
    · exact htop_c.continuousOn.congr fun p hp => by
        dsimp only [H_hom_fun]; have hp' : 0 ≤ (p.2.1 : Euc 2) 1 := hp; rw [ite_eq_left hp']
    · exact hbot_c.continuousOn.congr fun p hp => by
        dsimp only [H_hom_fun]
        by_cases h1 : 0 ≤ (p.2.1 : Euc 2) 1
        · rw [ite_eq_left h1]
          have hz1_0 : (p.2.1 : Euc 2) 1 = 0 := le_antisymm hp h1
          have hsq : (p.2.1 : Euc 2) 0 ^ 2 + (p.2.1 : Euc 2) 1 ^ 2 = 1 := by
            have hn := norm_eq_one_of_boundaryS1 p.2
            have h2 : ‖(p.2.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
            simpa [Real.norm_eq_abs, sq_abs] using h2
          rw [hz1_0] at hsq
          have h0sq : (p.2.1 : Euc 2) 0 ^ 2 = 1 := by linarith
          rcases sq_eq_one_iff.mp h0sq with hx1' | hx1'
          · have hf1 : ∀ h, (⟨(1 - (p.1 : ℝ)) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • x₁.1 +
                ((1 - (p.2.1 : Euc 2) 0) / 2) • x₂.1) +
                (p.1 : ℝ) • φ_A ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • p₁ +
                  ((1 - (p.2.1 : Euc 2) 0) / 2) • p₂), h⟩ : ClosedD2) = x₁ := fun _ => by
              apply Subtype.ext
              simp only [hx1', sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero, ← hx₁]
              rw [← add_smul, sub_add_cancel, one_smul]
            have hg1 : ∀ h0 h1, closedD2Seg y₁ y₂ ((1 - (p.2.1 : Euc 2) 0) / 2) h0 h1 = y₁ := fun _ _ => by
              apply Subtype.ext; simp [closedD2Seg, hx1']
            rw [hf1, hg1]; exact hmeet₁
          · have hf2 : ∀ h, (⟨(1 - (p.1 : ℝ)) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • x₁.1 +
                ((1 - (p.2.1 : Euc 2) 0) / 2) • x₂.1) +
                (p.1 : ℝ) • φ_A ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • p₁ +
                  ((1 - (p.2.1 : Euc 2) 0) / 2) • p₂), h⟩ : ClosedD2) = x₂ := fun _ => by
              apply Subtype.ext
              simp only [hx1', show (1 - (-1 : ℝ)) / 2 = 1 by norm_num, sub_self, zero_smul, one_smul, zero_add, ← hx₂]
              rw [← add_smul, sub_add_cancel, one_smul]
            have hg2 : ∀ h0 h1, closedD2Seg y₁ y₂ ((1 - (p.2.1 : Euc 2) 0) / 2) h0 h1 = y₂ := fun _ _ => by
              apply Subtype.ext; simp [closedD2Seg, hx1']
            rw [hf2, hg2]; exact hmeet₂
        · rw [ite_eq_right h1]
  let H_hom : C(unitInterval × BoundaryS1, M) := ⟨H_hom_fun, hH_cont⟩
  let γ_tgt : C(BoundaryS1, M) := whitneySegLoop f g x₁ x₂ y₁ y₂ hmeet₁ hmeet₂
  have hH0 : ∀ z : BoundaryS1, H_hom (0, z) = γ_tgt z := fun z => by
    change H_hom_fun (0, z) = _
    dsimp only [H_hom_fun, γ_tgt, whitneySegLoop, ContinuousMap.coe_mk]
    split_ifs with hz1
    · congr 1; apply Subtype.ext; simp [closedD2Seg]
    · rfl
  have hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_strip (boundaryS1ToD2 z) := fun z => by
    rw [hDs_bdy z]
    change H_hom_fun (1, z) = γ_strip_fun z
    dsimp only [H_hom_fun, γ_strip_fun]
    split_ifs with hz1
    · congr 1; apply Subtype.ext; simp
    · rfl
  obtain ⟨D, hD_bdy, hD_sub⟩ := swarm_glue_disc_and_boundary_homotopy D_strip γ_tgt H_hom hH0 hH1
  refine ⟨D, hD_bdy, ?_⟩
  rintro _ ⟨w, rfl⟩
  rcases hD_sub w with h1 | h2
  · exact Or.inr (hDs_sub h1)
  · rcases h2 with ⟨⟨s, z⟩, hEq⟩
    rw [← hEq]
    change H_hom_fun (s, z) ∈ _
    dsimp only [H_hom_fun]
    split_ifs
    · exact Or.inl ⟨⟨(1 - (s : ℝ)) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • x₁.1 +
          ((1 - (z.1 : Euc 2) 0) / 2) • x₂.1) +
          (s : ℝ) • φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ +
            ((1 - (z.1 : Euc 2) 0) / 2) • p₂),
        mem_closedBall_zero_iff.mpr (by linarith [hlin_half s z])⟩, hlin_half s z, rfl⟩
    · exact Or.inr (hg_seg _ _ _)

set_option maxHeartbeats 800000 in
/-- **Filling of a Self-Intersection Pair of `f` Inside `φ_A '' P_G` (`close3_fill_whitneySegLoop_self_in_patch`)**:
When `p₁, p₂, q₁, q₂ ∈ P_G`, `φ_A '' P_G ⊆ ball 0 (1/2)`, and `f (φ_A p) ∈ Ψ '' U` on `P_G` (where `Ψ`
embeds `U = Metric.thickening r_W parabLens4D`), builds an explicit filling disc `D : C(ClosedD2, M)` of
`whitneySegLoop f f (φ_A p₁) (φ_A p₂) (φ_A q₁) (φ_A q₂)` inside
`(f '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) ∪ Ψ '' U`! -/
theorem close3_fill_whitneySegLoop_self_in_patch
    {r_W : ℝ} (hrW : 0 < r_W) {Ψ : Euc4 → M}
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (Metric.thickening r_W parabLens4D))
    (hΨ_inj : Set.InjOn Ψ (Metric.thickening r_W parabLens4D))
    (hΨ_bij : ∀ z ∈ Metric.thickening r_W parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z))
    {f : C(ClosedD2, M)} (φ_A : Euc 2 ≃ₜ Euc 2)
    {P_G : Set (Euc 2)} (hPG_conv : Convex ℝ P_G)
    (hPG_half : φ_A '' P_G ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    {p₁ p₂ q₁ q₂ : Euc 2} (hp₁ : p₁ ∈ P_G) (hp₂ : p₂ ∈ P_G) (hq₁ : q₁ ∈ P_G) (hq₂ : q₂ ∈ P_G)
    {x₁ x₂ y₁ y₂ : ClosedD2}
    (hx₁ : x₁.1 = φ_A p₁) (hx₂ : x₂.1 = φ_A p₂) (hy₁ : y₁.1 = φ_A q₁) (hy₂ : y₂.1 = φ_A q₂)
    (hmeet₁ : f x₁ = f y₁) (hmeet₂ : f x₂ = f y₂)
    (hf_in : ∀ p ∈ P_G, ∀ h : ‖φ_A p‖ ≤ 1,
      f ⟨φ_A p, mem_closedBall_zero_iff.mpr h⟩ ∈ Ψ '' Metric.thickening r_W parabLens4D) :
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop f f x₁ x₂ y₁ y₂ hmeet₁ hmeet₂ z) ∧
      Set.range D ⊆ (f '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) ∪
        (Ψ '' Metric.thickening r_W parabLens4D) := by
  classical
  let U : Set Euc4 := Metric.thickening r_W parabLens4D
  have hseg_p : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → (1 - t) • p₁ + t • p₂ ∈ P_G := fun t ht0 ht1 =>
    hPG_conv hp₁ hp₂ (by linarith) ht0 (by ring)
  have hseg_q : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → (1 - t) • q₁ + t • q₂ ∈ P_G := fun t ht0 ht1 =>
    hPG_conv hq₁ hq₂ (by linarith) ht0 (by ring)
  have hφp_half : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ‖φ_A ((1 - t) • p₁ + t • p₂)‖ < 1 / 2 := fun t ht0 ht1 =>
    mem_ball_zero_iff.mp (hPG_half ⟨_, hseg_p t ht0 ht1, rfl⟩)
  have hφq_half : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ‖φ_A ((1 - t) • q₁ + t • q₂)‖ < 1 / 2 := fun t ht0 ht1 =>
    mem_ball_zero_iff.mp (hPG_half ⟨_, hseg_q t ht0 ht1, rfl⟩)
  have hx1_half : ‖(x₁ : Euc 2)‖ < 1 / 2 := hx₁ ▸ mem_ball_zero_iff.mp (hPG_half ⟨p₁, hp₁, rfl⟩)
  have hx2_half : ‖(x₂ : Euc 2)‖ < 1 / 2 := hx₂ ▸ mem_ball_zero_iff.mp (hPG_half ⟨p₂, hp₂, rfl⟩)
  have hy1_half : ‖(y₁ : Euc 2)‖ < 1 / 2 := hy₁ ▸ mem_ball_zero_iff.mp (hPG_half ⟨q₁, hq₁, rfl⟩)
  have hy2_half : ‖(y₂ : Euc 2)‖ < 1 / 2 := hy₂ ▸ mem_ball_zero_iff.mp (hPG_half ⟨q₂, hq₂, rfl⟩)
  have hconv_half : ∀ (s a b : ℝ), 0 ≤ s → s ≤ 1 → a < 1 / 2 → b < 1 / 2 →
      (1 - s) * a + s * b < 1 / 2 := fun s a b hs0 hs1 ha hb => by
    by_cases hs : s = 0
    · rw [hs]; linarith
    · nlinarith [lt_of_le_of_ne hs0 (Ne.symm hs)]
  -- Both halves use the strip segments inside `P_G` so the whole loop lies in `Ψ '' U`:
  let γ_strip_fun : BoundaryS1 → M := fun z =>
    let t : ℝ := (1 - (z.1 : Euc 2) 0) / 2
    have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [(abs_le.mp hx0).2]
    have ht1 : t ≤ 1 := by dsimp [t]; linarith [(abs_le.mp hx0).1]
    if 0 ≤ (z.1 : Euc 2) 1 then
      f ⟨φ_A ((1 - t) • p₁ + t • p₂), mem_closedBall_zero_iff.mpr (by linarith [hφp_half t ht0 ht1])⟩
    else
      f ⟨φ_A ((1 - t) • q₁ + t • q₂), mem_closedBall_zero_iff.mpr (by linarith [hφq_half t ht0 ht1])⟩
  have hγs_cont : Continuous γ_strip_fun := by
    let S₁ : Set BoundaryS1 := {z | 0 ≤ (z.1 : Euc 2) 1}
    let S₂ : Set BoundaryS1 := {z | (z.1 : Euc 2) 1 ≤ 0}
    have hz0_c : Continuous (fun z : BoundaryS1 => (z.1 : Euc 2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
    have hz1_c : Continuous (fun z : BoundaryS1 => (z.1 : Euc 2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
    have ht_c : Continuous (fun z : BoundaryS1 => (1 - (z.1 : Euc 2) 0) / 2) :=
      (continuous_const.sub hz0_c).div_const 2
    have hS₁ : IsClosed S₁ := isClosed_le continuous_const hz1_c
    have hS₂ : IsClosed S₂ := isClosed_le hz1_c continuous_const
    have htop_c : Continuous (fun z : BoundaryS1 =>
        f ⟨φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ + ((1 - (z.1 : Euc 2) 0) / 2) • p₂), by
          have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
            simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
          have hlt := hφp_half ((1 - (z.1 : Euc 2) 0) / 2)
            (by linarith [(abs_le.mp hx0).2]) (by linarith [(abs_le.mp hx0).1])
          exact mem_closedBall_zero_iff.mpr (by linarith)⟩) :=
      f.continuous.comp (Continuous.subtype_mk
        (φ_A.continuous.comp (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const))) _)
    have hbot_c : Continuous (fun z : BoundaryS1 =>
        f ⟨φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • q₁ + ((1 - (z.1 : Euc 2) 0) / 2) • q₂), by
          have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
            simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
          have hlt := hφq_half ((1 - (z.1 : Euc 2) 0) / 2)
            (by linarith [(abs_le.mp hx0).2]) (by linarith [(abs_le.mp hx0).1])
          exact mem_closedBall_zero_iff.mpr (by linarith)⟩) :=
      f.continuous.comp (Continuous.subtype_mk
        (φ_A.continuous.comp (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const))) _)
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext z; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
    · exact htop_c.continuousOn.congr fun z hz => by
        dsimp only [γ_strip_fun]; have hz' : 0 ≤ (z.1 : Euc 2) 1 := hz; rw [ite_eq_left hz']
    · exact hbot_c.continuousOn.congr fun z hz => by
        dsimp only [γ_strip_fun]
        by_cases h1 : 0 ≤ (z.1 : Euc 2) 1
        · rw [ite_eq_left h1]
          have hz1_0 : (z.1 : Euc 2) 1 = 0 := le_antisymm hz h1
          have hsq : (z.1 : Euc 2) 0 ^ 2 + (z.1 : Euc 2) 1 ^ 2 = 1 := by
            have hn := norm_eq_one_of_boundaryS1 z
            have h2 : ‖(z.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
            simpa [Real.norm_eq_abs, sq_abs] using h2
          rw [hz1_0] at hsq
          have h0sq : (z.1 : Euc 2) 0 ^ 2 = 1 := by linarith
          rcases sq_eq_one_iff.mp h0sq with hx1' | hx1'
          · have hf1 : ∀ h, (⟨φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ + ((1 - (z.1 : Euc 2) 0) / 2) • p₂), h⟩ : ClosedD2) = x₁ :=
              fun _ => Subtype.ext (by simp [hx1', hx₁])
            have hq1' : ∀ h, (⟨φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • q₁ + ((1 - (z.1 : Euc 2) 0) / 2) • q₂), h⟩ : ClosedD2) = y₁ :=
              fun _ => Subtype.ext (by simp [hx1', hy₁])
            rw [hf1, hq1']; exact hmeet₁
          · have hf2 : ∀ h, (⟨φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ + ((1 - (z.1 : Euc 2) 0) / 2) • p₂), h⟩ : ClosedD2) = x₂ :=
              fun _ => Subtype.ext (by simp [hx1', hx₂])
            have hq2' : ∀ h, (⟨φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • q₁ + ((1 - (z.1 : Euc 2) 0) / 2) • q₂), h⟩ : ClosedD2) = y₂ :=
              fun _ => Subtype.ext (by simp [hx1', hy₂])
            rw [hf2, hq2']; exact hmeet₂
        · rw [ite_eq_right h1]
  let γ_strip : C(BoundaryS1, M) := ⟨γ_strip_fun, hγs_cont⟩
  have hγs_sub : Set.range γ_strip ⊆ Ψ '' U := by
    rintro _ ⟨z, rfl⟩
    change γ_strip_fun z ∈ Ψ '' U
    have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0).2]
    have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0).1]
    dsimp only [γ_strip_fun]
    split_ifs
    · exact hf_in _ (hseg_p ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1)
        (by linarith [hφp_half ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1])
    · exact hf_in _ (hseg_q ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1)
        (by linarith [hφq_half ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1])
  obtain ⟨D_strip, hDs_bdy, hDs_sub⟩ :=
    close3_fill_loop_in_embedded_thickening hrW hΨ_sm hΨ_inj hΨ_bij γ_strip hγs_sub
  -- Linear homotopy in `ball 0 (1/2)` on BOTH halves simultaneously:
  have hlinP_half : ∀ (s : unitInterval) (z : BoundaryS1),
      let t := (1 - (z.1 : Euc 2) 0) / 2
      ‖(1 - (s : ℝ)) • ((1 - t) • x₁.1 + t • x₂.1) +
        (s : ℝ) • φ_A ((1 - t) • p₁ + t • p₂)‖ < 1 / 2 := fun s z => by
    have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0).2]
    have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0).1]
    have h1 : ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • x₁.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x₂.1‖ < 1 / 2 := by
      calc _ ≤ ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • x₁.1‖ + ‖((1 - (z.1 : Euc 2) 0) / 2) • x₂.1‖ := norm_add_le _ _
        _ = (1 - (1 - (z.1 : Euc 2) 0) / 2) * ‖x₁.1‖ + ((1 - (z.1 : Euc 2) 0) / 2) * ‖x₂.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        _ < 1 / 2 := hconv_half _ _ _ ht0 ht1 hx1_half hx2_half
    calc _ ≤ ‖(1 - (s : ℝ)) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • x₁.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x₂.1)‖ +
          ‖(s : ℝ) • φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ + ((1 - (z.1 : Euc 2) 0) / 2) • p₂)‖ := norm_add_le _ _
      _ = (1 - (s : ℝ)) * ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • x₁.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x₂.1‖ +
          (s : ℝ) * ‖φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ + ((1 - (z.1 : Euc 2) 0) / 2) • p₂)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [s.2.2]), Real.norm_of_nonneg s.2.1]
      _ < 1 / 2 := hconv_half _ _ _ s.2.1 s.2.2 h1 (hφp_half _ ht0 ht1)
  have hlinQ_half : ∀ (s : unitInterval) (z : BoundaryS1),
      let t := (1 - (z.1 : Euc 2) 0) / 2
      ‖(1 - (s : ℝ)) • ((1 - t) • y₁.1 + t • y₂.1) +
        (s : ℝ) • φ_A ((1 - t) • q₁ + t • q₂)‖ < 1 / 2 := fun s z => by
    have hx0 : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0).2]
    have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0).1]
    have h1 : ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • y₁.1 + ((1 - (z.1 : Euc 2) 0) / 2) • y₂.1‖ < 1 / 2 := by
      calc _ ≤ ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • y₁.1‖ + ‖((1 - (z.1 : Euc 2) 0) / 2) • y₂.1‖ := norm_add_le _ _
        _ = (1 - (1 - (z.1 : Euc 2) 0) / 2) * ‖y₁.1‖ + ((1 - (z.1 : Euc 2) 0) / 2) * ‖y₂.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        _ < 1 / 2 := hconv_half _ _ _ ht0 ht1 hy1_half hy2_half
    calc _ ≤ ‖(1 - (s : ℝ)) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • y₁.1 + ((1 - (z.1 : Euc 2) 0) / 2) • y₂.1)‖ +
          ‖(s : ℝ) • φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • q₁ + ((1 - (z.1 : Euc 2) 0) / 2) • q₂)‖ := norm_add_le _ _
      _ = (1 - (s : ℝ)) * ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • y₁.1 + ((1 - (z.1 : Euc 2) 0) / 2) • y₂.1‖ +
          (s : ℝ) * ‖φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • q₁ + ((1 - (z.1 : Euc 2) 0) / 2) • q₂)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [s.2.2]), Real.norm_of_nonneg s.2.1]
      _ < 1 / 2 := hconv_half _ _ _ s.2.1 s.2.2 h1 (hφq_half _ ht0 ht1)
  let H_hom_fun : unitInterval × BoundaryS1 → M := fun p =>
    let s := p.1
    let z := p.2
    let t := (1 - (z.1 : Euc 2) 0) / 2
    if 0 ≤ (z.1 : Euc 2) 1 then
      f ⟨(1 - (s : ℝ)) • ((1 - t) • x₁.1 + t • x₂.1) + (s : ℝ) • φ_A ((1 - t) • p₁ + t • p₂),
        mem_closedBall_zero_iff.mpr (by linarith [hlinP_half s z])⟩
    else
      f ⟨(1 - (s : ℝ)) • ((1 - t) • y₁.1 + t • y₂.1) + (s : ℝ) • φ_A ((1 - t) • q₁ + t • q₂),
        mem_closedBall_zero_iff.mpr (by linarith [hlinQ_half s z])⟩
  have hH_cont : Continuous H_hom_fun := by
    let S₁ : Set (unitInterval × BoundaryS1) := {p | 0 ≤ (p.2.1 : Euc 2) 1}
    let S₂ : Set (unitInterval × BoundaryS1) := {p | (p.2.1 : Euc 2) 1 ≤ 0}
    have hz0_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hz1_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hs_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ht_c : Continuous (fun p : unitInterval × BoundaryS1 => (1 - (p.2.1 : Euc 2) 0) / 2) :=
      (continuous_const.sub hz0_c).div_const 2
    have hS₁ : IsClosed S₁ := isClosed_le continuous_const hz1_c
    have hS₂ : IsClosed S₂ := isClosed_le hz1_c continuous_const
    have htop_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        f ⟨(1 - (p.1 : ℝ)) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • x₁.1 + ((1 - (p.2.1 : Euc 2) 0) / 2) • x₂.1) +
          (p.1 : ℝ) • φ_A ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • p₁ + ((1 - (p.2.1 : Euc 2) 0) / 2) • p₂),
          mem_closedBall_zero_iff.mpr (by linarith [hlinP_half p.1 p.2])⟩) :=
      f.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub hs_c).smul
            (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const))).add
          (hs_c.smul (φ_A.continuous.comp
            (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const))))) _)
    have hbot_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        f ⟨(1 - (p.1 : ℝ)) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • y₁.1 + ((1 - (p.2.1 : Euc 2) 0) / 2) • y₂.1) +
          (p.1 : ℝ) • φ_A ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • q₁ + ((1 - (p.2.1 : Euc 2) 0) / 2) • q₂),
          mem_closedBall_zero_iff.mpr (by linarith [hlinQ_half p.1 p.2])⟩) :=
      f.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub hs_c).smul
            (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const))).add
          (hs_c.smul (φ_A.continuous.comp
            (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const))))) _)
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
    · exact htop_c.continuousOn.congr fun p hp => by
        dsimp only [H_hom_fun]; have hp' : 0 ≤ (p.2.1 : Euc 2) 1 := hp; rw [ite_eq_left hp']
    · exact hbot_c.continuousOn.congr fun p hp => by
        dsimp only [H_hom_fun]
        by_cases h1 : 0 ≤ (p.2.1 : Euc 2) 1
        · rw [ite_eq_left h1]
          have hz1_0 : (p.2.1 : Euc 2) 1 = 0 := le_antisymm hp h1
          have hsq : (p.2.1 : Euc 2) 0 ^ 2 + (p.2.1 : Euc 2) 1 ^ 2 = 1 := by
            have hn := norm_eq_one_of_boundaryS1 p.2
            have h2 : ‖(p.2.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
            simpa [Real.norm_eq_abs, sq_abs] using h2
          rw [hz1_0] at hsq
          have h0sq : (p.2.1 : Euc 2) 0 ^ 2 = 1 := by linarith
          rcases sq_eq_one_iff.mp h0sq with hx1' | hx1'
          · have hf1 : ∀ h, (⟨(1 - (p.1 : ℝ)) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • x₁.1 +
                ((1 - (p.2.1 : Euc 2) 0) / 2) • x₂.1) +
                (p.1 : ℝ) • φ_A ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • p₁ +
                  ((1 - (p.2.1 : Euc 2) 0) / 2) • p₂), h⟩ : ClosedD2) = x₁ := fun _ => by
              apply Subtype.ext
              simp only [hx1', sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero, ← hx₁]
              rw [← add_smul, sub_add_cancel, one_smul]
            have hg1 : ∀ h, (⟨(1 - (p.1 : ℝ)) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • y₁.1 +
                ((1 - (p.2.1 : Euc 2) 0) / 2) • y₂.1) +
                (p.1 : ℝ) • φ_A ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • q₁ +
                  ((1 - (p.2.1 : Euc 2) 0) / 2) • q₂), h⟩ : ClosedD2) = y₁ := fun _ => by
              apply Subtype.ext
              simp only [hx1', sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero, ← hy₁]
              rw [← add_smul, sub_add_cancel, one_smul]
            rw [hf1, hg1]; exact hmeet₁
          · have hf2 : ∀ h, (⟨(1 - (p.1 : ℝ)) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • x₁.1 +
                ((1 - (p.2.1 : Euc 2) 0) / 2) • x₂.1) +
                (p.1 : ℝ) • φ_A ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • p₁ +
                  ((1 - (p.2.1 : Euc 2) 0) / 2) • p₂), h⟩ : ClosedD2) = x₂ := fun _ => by
              apply Subtype.ext
              simp only [hx1', show (1 - (-1 : ℝ)) / 2 = 1 by norm_num, sub_self, zero_smul, one_smul, zero_add, ← hx₂]
              rw [← add_smul, sub_add_cancel, one_smul]
            have hg2 : ∀ h, (⟨(1 - (p.1 : ℝ)) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • y₁.1 +
                ((1 - (p.2.1 : Euc 2) 0) / 2) • y₂.1) +
                (p.1 : ℝ) • φ_A ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • q₁ +
                  ((1 - (p.2.1 : Euc 2) 0) / 2) • q₂), h⟩ : ClosedD2) = y₂ := fun _ => by
              apply Subtype.ext
              simp only [hx1', show (1 - (-1 : ℝ)) / 2 = 1 by norm_num, sub_self, zero_smul, one_smul, zero_add, ← hy₂]
              rw [← add_smul, sub_add_cancel, one_smul]
            rw [hf2, hg2]; exact hmeet₂
        · rw [ite_eq_right h1]
  let H_hom : C(unitInterval × BoundaryS1, M) := ⟨H_hom_fun, hH_cont⟩
  let γ_tgt : C(BoundaryS1, M) := whitneySegLoop f f x₁ x₂ y₁ y₂ hmeet₁ hmeet₂
  have hH0 : ∀ z : BoundaryS1, H_hom (0, z) = γ_tgt z := fun z => by
    change H_hom_fun (0, z) = _
    dsimp only [H_hom_fun, γ_tgt, whitneySegLoop, ContinuousMap.coe_mk]
    split_ifs <;> (congr 1; apply Subtype.ext; simp [closedD2Seg])
  have hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_strip (boundaryS1ToD2 z) := fun z => by
    rw [hDs_bdy z]
    change H_hom_fun (1, z) = γ_strip_fun z
    dsimp only [H_hom_fun, γ_strip_fun]
    split_ifs <;> (congr 1; apply Subtype.ext; simp)
  obtain ⟨D, hD_bdy, hD_sub⟩ := swarm_glue_disc_and_boundary_homotopy D_strip γ_tgt H_hom hH0 hH1
  refine ⟨D, hD_bdy, ?_⟩
  rintro _ ⟨w, rfl⟩
  rcases hD_sub w with h1 | h2
  · exact Or.inr (hDs_sub h1)
  · rcases h2 with ⟨⟨s, z⟩, hEq⟩
    rw [← hEq]
    change H_hom_fun (s, z) ∈ _
    dsimp only [H_hom_fun]
    split_ifs
    · exact Or.inl ⟨⟨(1 - (s : ℝ)) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • x₁.1 +
          ((1 - (z.1 : Euc 2) 0) / 2) • x₂.1) +
          (s : ℝ) • φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • p₁ +
            ((1 - (z.1 : Euc 2) 0) / 2) • p₂),
        mem_closedBall_zero_iff.mpr (by linarith [hlinP_half s z])⟩, hlinP_half s z, rfl⟩
    · exact Or.inl ⟨⟨(1 - (s : ℝ)) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • y₁.1 +
          ((1 - (z.1 : Euc 2) 0) / 2) • y₂.1) +
          (s : ℝ) • φ_A ((1 - (1 - (z.1 : Euc 2) 0) / 2) • q₁ +
            ((1 - (z.1 : Euc 2) 0) / 2) • q₂),
        mem_closedBall_zero_iff.mpr (by linarith [hlinQ_half s z])⟩, hlinQ_half s z, rfl⟩

end ContractibleThickeningFill

/-! ## Section 2: Pushing Self-Double Points Off `parabSheetF` to Embed a Framed Whitney Disc -/

section EmbedWhitneyDisc

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma close3_embed24_contDiff :
    ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  · exact contDiff_const

private lemma close3_diffeo_comp_bij_fderiv
    {Ψ_q : M ≃ₜ M}
    (hΨq_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q)
    (hΨq_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q.symm)
    {F : Euc4 → M} {z : Euc4}
    (hF_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z)
    (hF_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_q (F z)) ∘ (Ψ_q ∘ F)) z) := by
  let f1 : Euc4 → Euc4 := chartAt Euc4 (Ψ_q (F z)) ∘ Ψ_q ∘ (chartAt Euc4 (F z)).symm
  let f2 : Euc4 → Euc4 := chartAt Euc4 (F z) ∘ Ψ_q.symm ∘ (chartAt Euc4 (Ψ_q (F z))).symm
  have hf1_at : ContDiffAt ℝ ∞ f1 (chartAt Euc4 (F z) (F z)) := by
    refine contMDiffAt_iff_contDiffAt.mp ?_
    have hc1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Ψ_q (F z))) (Ψ_q (F z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hc2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F z)).symm (chartAt Euc4 (F z) (F z)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_target Euc4 _)
    have hsym : (chartAt Euc4 (F z)).symm (chartAt Euc4 (F z) (F z)) = F z :=
      (chartAt Euc4 (F z)).left_inv (mem_chart_source Euc4 _)
    have hcomp1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Ψ_q (F z)) ∘ Ψ_q) (F z) :=
      hc1.comp (F z) hΨq_sm.contMDiffAt
    exact (show ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Ψ_q (F z)) ∘ Ψ_q)
        ((chartAt Euc4 (F z)).symm (chartAt Euc4 (F z) (F z))) by rw [hsym]; exact hcomp1).comp
      (chartAt Euc4 (F z) (F z)) hc2
  have hf2_at : ContDiffAt ℝ ∞ f2 (chartAt Euc4 (Ψ_q (F z)) (Ψ_q (F z))) := by
    refine contMDiffAt_iff_contDiffAt.mp ?_
    have hc1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F z)) (F z) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hc2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Ψ_q (F z))).symm
        (chartAt Euc4 (Ψ_q (F z)) (Ψ_q (F z))) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_target Euc4 _)
    have hsym : (chartAt Euc4 (Ψ_q (F z))).symm (chartAt Euc4 (Ψ_q (F z)) (Ψ_q (F z))) = Ψ_q (F z) :=
      (chartAt Euc4 (Ψ_q (F z))).left_inv (mem_chart_source Euc4 _)
    have hcomp1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F z) ∘ Ψ_q.symm) (Ψ_q (F z)) :=
      (by simpa [Ψ_q.symm_apply_apply] using hc1 :
        ContMDiffAt _ _ ∞ (chartAt Euc4 (F z)) (Ψ_q.symm (Ψ_q (F z)))).comp (Ψ_q (F z)) hΨq_symm_sm.contMDiffAt
    exact (show ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F z) ∘ Ψ_q.symm)
        ((chartAt Euc4 (Ψ_q (F z))).symm (chartAt Euc4 (Ψ_q (F z)) (Ψ_q (F z)))) by rw [hsym]; exact hcomp1).comp
      (chartAt Euc4 (Ψ_q (F z)) (Ψ_q (F z))) hc2
  have hf1_pt : f1 (chartAt Euc4 (F z) (F z)) = chartAt Euc4 (Ψ_q (F z)) (Ψ_q (F z)) := by
    dsimp only [f1, Function.comp_apply]; rw [(chartAt Euc4 (F z)).left_inv (mem_chart_source Euc4 _)]
  have hev_id : (f2 ∘ f1) =ᶠ[𝓝 (chartAt Euc4 (F z) (F z))] id := by
    have hmem1 : (chartAt Euc4 (F z)).target ∈ 𝓝 (chartAt Euc4 (F z) (F z)) :=
      (chartAt Euc4 (F z)).open_target.mem_nhds (mem_chart_target Euc4 _)
    have hmem2 : (chartAt Euc4 (F z)).symm ⁻¹' (Ψ_q ⁻¹' (chartAt Euc4 (Ψ_q (F z))).source) ∈
        𝓝 (chartAt Euc4 (F z) (F z)) :=
      ((chartAt Euc4 (F z)).continuousAt_symm (mem_chart_target Euc4 _)).preimage_mem_nhds
        (by rw [(chartAt Euc4 (F z)).left_inv (mem_chart_source Euc4 _)]
            exact hΨq_sm.continuous.continuousAt.preimage_mem_nhds
              ((chartAt Euc4 (Ψ_q (F z))).open_source.mem_nhds (mem_chart_source Euc4 _)))
    filter_upwards [hmem1, hmem2] with x hx1 hx2
    dsimp only [Function.comp_apply, f1, f2, id]
    rw [(chartAt Euc4 (Ψ_q (F z))).left_inv hx2, Ψ_q.symm_apply_apply,
      (chartAt Euc4 (F z)).right_inv hx1]
  have hcomp_id : (fderiv ℝ f2 (f1 (chartAt Euc4 (F z) (F z)))).comp
      (fderiv ℝ f1 (chartAt Euc4 (F z) (F z))) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp _ (by rw [hf1_pt]; exact hf2_at.differentiableAt (by simp))
      (hf1_at.differentiableAt (by simp)), hev_id.fderiv_eq, fderiv_id]
  have hΨ_bij_pt : Function.Bijective (fderiv ℝ f1 (chartAt Euc4 (F z) (F z))) := by
    have hinj : Function.Injective (fderiv ℝ f1 (chartAt Euc4 (F z) (F z))) := fun v₁ v₂ hEq => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp_id
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp_id
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hEq]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hev_comp : (chartAt Euc4 (Ψ_q (F z)) ∘ (Ψ_q ∘ F)) =ᶠ[𝓝 z] (f1 ∘ (chartAt Euc4 (F z) ∘ F)) := by
    filter_upwards [hF_at.continuousAt.preimage_mem_nhds
      ((chartAt Euc4 (F z)).open_source.mem_nhds (mem_chart_source Euc4 _))] with w hw
    dsimp only [Function.comp_apply, f1]
    rw [(chartAt Euc4 (F z)).left_inv hw]
  rw [hev_comp.fderiv_eq]
  have hd_F : DifferentiableAt ℝ (chartAt Euc4 (F z) ∘ F) z := by
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F z)) (F z) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp z hF_at)).differentiableAt (by simp)
  rw [fderiv_comp z (hf1_at.differentiableAt (by simp)) hd_F]
  exact hΨ_bij_pt.comp hF_bij

private lemma close3_isCompact_parabLensBdry4D : IsCompact parabLensBdry4D := by
  have hcl : IsClosed parabLensBdry4D := by
    have h0 : IsClosed {x : Euc4 | x 0 = 0} :=
      isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const
    have h3 : IsClosed {x : Euc4 | x 3 = 0} :=
      isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous continuous_const
    have h1 : IsClosed {x : Euc4 | |x 1| ≤ 1} :=
      isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const
    have hlo : IsClosed {x : Euc4 | x 2 = x 1 ^ 2 - 1} :=
      isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2).sub continuous_const)
    have hhi : IsClosed {x : Euc4 | x 2 = 1 - x 1 ^ 2} :=
      isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
        (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2))
    exact h0.inter (h3.inter (h1.inter (hlo.union hhi)))
  refine (isCompact_closedBall (0 : Euc4) 4).of_isClosed_subset hcl fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have hx1 : |x 1| ≤ 1 := hx.2.2.1
  have hx1sq : x 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
  have hx2 : |x 2| ≤ 1 := by
    rcases hx.2.2.2 with h | h <;> rw [h, abs_le] <;> constructor <;> nlinarith [sq_nonneg (x 1)]
  have hsq : ‖x‖ ^ 2 ≤ 4 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [hx.1, hx.2.1, Real.norm_eq_abs, abs_zero, sq_abs]
    have hx2sq : x 2 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 2)]
    nlinarith
  nlinarith [norm_nonneg x]

private lemma close3_parabSheetF_mem_thickening
    {r_top' s t : ℝ} (hr0 : 0 < r_top') (hr1 : r_top' < 1)
    (hs : |s| ≤ 1 + r_top' / 8) (ht : |t| < r_top' / 8) :
    parabSheetF (WithLp.toLp 2 ![s, t]) ∈ Metric.thickening r_top' parabLensBdry4D := by
  let s_cl : ℝ := max (-1) (min 1 s)
  have hscl_abs : |s_cl| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hscl_diff : |s - s_cl| ≤ r_top' / 8 := by
    rcases abs_le.mp hs with ⟨hlo, hhi⟩
    by_cases h1 : s ≤ -1
    · have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
      rw [this, abs_of_nonpos (by linarith)]; linarith
    · by_cases h2 : 1 ≤ s
      · have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
        rw [this, abs_of_nonneg (by linarith)]; linarith
      · push Not at h1 h2
        have : s_cl = s := by dsimp [s_cl]; rw [min_eq_right h2.le, max_eq_right h1.le]
        rw [this, sub_self, abs_zero]; linarith
  refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0],
    ⟨rfl, rfl, hscl_abs, Or.inl rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖parabSheetF (WithLp.toLp 2 ![s, t]) - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]‖ ^ 2 =
      (s - s_cl) ^ 2 + (s ^ 2 - s_cl ^ 2) ^ 2 + t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [parabSheetF, Real.norm_eq_abs, sq_abs]
  have hsum_le : |s + s_cl| ≤ 3 := (abs_add_le s s_cl).trans (by linarith [hs, hscl_abs])
  have hsq_diff : |s ^ 2 - s_cl ^ 2| ≤ 3 * (r_top' / 8) := by
    rw [show s ^ 2 - s_cl ^ 2 = (s + s_cl) * (s - s_cl) by ring, abs_mul]
    exact mul_le_mul hsum_le hscl_diff (abs_nonneg _) (by norm_num)
  have h1' : (s - s_cl) ^ 2 ≤ (r_top' / 8) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (s - s_cl), hr0]) hscl_diff
  have h2' : (s ^ 2 - s_cl ^ 2) ^ 2 ≤ (3 * (r_top' / 8)) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (s ^ 2 - s_cl ^ 2), hr0]) hsq_diff
  have h3' : t ^ 2 ≤ (r_top' / 8) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg t, hr0]) ht.le
  nlinarith [norm_nonneg (parabSheetF (WithLp.toLp 2 ![s, t]) - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]), hr0]

private lemma close3_parabSheetG_mem_thickening
    {r_top' t s : ℝ} (hr0 : 0 < r_top') (hr1 : r_top' < 1)
    (hs : |s| ≤ 1 + r_top' / 8) (ht : |t| < r_top' / 8) :
    parabSheetG (WithLp.toLp 2 ![t, s]) ∈ Metric.thickening r_top' parabLensBdry4D := by
  let s_cl : ℝ := max (-1) (min 1 s)
  have hscl_abs : |s_cl| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hscl_diff : |s - s_cl| ≤ r_top' / 8 := by
    rcases abs_le.mp hs with ⟨hlo, hhi⟩
    by_cases h1 : s ≤ -1
    · have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
      rw [this, abs_of_nonpos (by linarith)]; linarith
    · by_cases h2 : 1 ≤ s
      · have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
        rw [this, abs_of_nonneg (by linarith)]; linarith
      · push Not at h1 h2
        have : s_cl = s := by dsimp [s_cl]; rw [min_eq_right h2.le, max_eq_right h1.le]
        rw [this, sub_self, abs_zero]; linarith
  refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s_cl, 1 - s_cl ^ 2, 0],
    ⟨rfl, rfl, hscl_abs, Or.inr rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖parabSheetG (WithLp.toLp 2 ![t, s]) - WithLp.toLp 2 ![(0 : ℝ), s_cl, 1 - s_cl ^ 2, 0]‖ ^ 2 =
      t ^ 2 + (s - s_cl) ^ 2 + (s_cl ^ 2 - s ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [parabSheetG, Real.norm_eq_abs, sq_abs]
  have hsum_le : |s + s_cl| ≤ 3 := (abs_add_le s s_cl).trans (by linarith [hs, hscl_abs])
  have hsq_diff : |s_cl ^ 2 - s ^ 2| ≤ 3 * (r_top' / 8) := by
    rw [show s_cl ^ 2 - s ^ 2 = -((s + s_cl) * (s - s_cl)) by ring, abs_neg, abs_mul]
    exact mul_le_mul hsum_le hscl_diff (abs_nonneg _) (by norm_num)
  have h1' : (s - s_cl) ^ 2 ≤ (r_top' / 8) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (s - s_cl), hr0]) hscl_diff
  have h2' : (s_cl ^ 2 - s ^ 2) ^ 2 ≤ (3 * (r_top' / 8)) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (s_cl ^ 2 - s ^ 2), hr0]) hsq_diff
  have h3' : t ^ 2 ≤ (r_top' / 8) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg t, hr0]) ht.le
  nlinarith [norm_nonneg (parabSheetG (WithLp.toLp 2 ![t, s]) - WithLp.toLp 2 ![(0 : ℝ), s_cl, 1 - s_cl ^ 2, 0]), hr0]

set_option maxHeartbeats 6000000 in
/-- Steps 1–7 of `close3_push_one_self_dp_to_lower`: builds the lifted Fig. 15.9 ambient
diffeomorphism `Ψ_q`, compact support `K_supp`, local patch radius `r_u`, and characterizes
the two explicit transverse hits on `parabSheetF` cleanly decoupled from Step 8 patching. -/
private theorem close3_push_one_self_dp_diffeo
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {a_r b_r : Euc 2} (ha_int : a_r ∈ parabLensInt2D) (hb_int : b_r ∈ parabLensInt2D)
    (hab_ne : a_r ≠ b_r) (hab_eq : W.wCore a_r = W.wCore b_r)
    (hNoTriple : ∀ p ∈ parabLens2D, ∀ q₁ ∈ parabLens2D, ∀ q₂ ∈ parabLens2D,
      p ≠ q₁ → p ≠ q₂ → q₁ ≠ q₂ → W.wCore p = W.wCore q₁ → W.wCore p ≠ W.wCore q₂)
    (hb_inner : b_r ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8))
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite) (ha_Z : a_r ∉ Z_W) (hb_Z : b_r ∉ Z_W)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → p ∉ Z_W → W.wCore p ∈ U_nbhd) :
    ∃ (Ψ_q : Homeomorph M M) (K_supp : Set M) (r_b0 r_u σ : ℝ)
      (u_pos u_neg q_pos q_neg : Euc 2),
      0 < r_u ∧ r_u < r_b0 ∧ 0 < σ ∧ 40 * σ ≤ W.r_top / 16 ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q.symm ∧
      (∀ y, y ∉ K_supp → Ψ_q y = y ∧ Ψ_q.symm y = y) ∧
      IsCompact K_supp ∧ K_supp ⊆ U_nbhd ∧ Disjoint K_supp K_avoid ∧
      K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ y ∈ K_supp, Ψ_q y ∈ K_supp) ∧
      (Metric.closedBall b_r r_b0 ⊆ parabLensInt2D ∧
        Metric.closedBall b_r r_b0 ⊆ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) ∧
        Set.InjOn W.wCore (Metric.closedBall b_r r_b0) ∧
        (∀ u ∈ Metric.closedBall b_r r_b0, u ≠ b_r →
          u ∉ (Prod.fst '' {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
            pq.1 ≠ pq.2 ∧ W.wCore pq.1 = W.wCore pq.2}) ∧ u ∉ Z_W) ∧
        (∀ u ∈ Metric.closedBall b_r r_b0, W.wCore u ∉ K_avoid)) ∧
      (∀ u ∈ Metric.closedBall b_r r_u, W.wCore u ∈ K_supp → u ∈ Metric.ball b_r (r_u / 2)) ∧
      (∀ u ∈ Metric.ball b_r r_u, ∀ p ∈ parabLens2D, p ∉ Metric.ball b_r r_u → Ψ_q (W.wCore u) ≠ W.wCore p) ∧
      u_pos ∈ Metric.ball b_r (r_u / 2) ∧ u_neg ∈ Metric.ball b_r (r_u / 2) ∧ u_pos ≠ u_neg ∧
      |q_pos 0| < 1 ∧ |q_neg 0| < 1 ∧
      q_pos 1 = σ * fingerRoot ∧ q_neg 1 = -(σ * fingerRoot) ∧ q_pos ≠ q_neg ∧
      Ψ_q (W.wCore u_pos) = Φ_col (parabSheetF q_pos) ∧
      Ψ_q (W.wCore u_neg) = Φ_col (parabSheetF q_neg) ∧
      IsManifoldTransverseAt 4 (Ψ_q ∘ W.wCore) (Φ_col ∘ parabSheetF) u_pos q_pos ∧
      IsManifoldTransverseAt 4 (Ψ_q ∘ W.wCore) (Φ_col ∘ parabSheetF) u_neg q_neg ∧
      (∀ p ∈ Metric.closedBall b_r r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        Ψ_q (W.wCore p) = Φ_col (parabSheetF q) → Ψ_q (W.wCore p) ∈ K_supp →
        (p = u_pos ∧ q = q_pos) ∨ (p = u_neg ∧ q = q_neg)) ∧
      (∀ p ∈ parabLensInt2D, p ∉ Metric.ball b_r r_u →
        ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        W.wCore p = Φ_col (parabSheetF q) → W.wCore p ∈ K_supp → False) := by
  classical
  -- Step 1: Pick guiding slope `c` from `a_r` down to `parabSheetF` avoiding `Z_W ∪ (Z_dp \ {a_r})`!
  let Z_dp : Set (Euc 2) := Prod.fst '' {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
    pq.1 ≠ pq.2 ∧ W.wCore pq.1 = W.wCore pq.2}
  have hZdp_fin : Z_dp.Finite := W.core_finite_dp.image Prod.fst
  let Z_all : Set (Euc 2) := Z_W ∪ (Z_dp \ {a_r})
  have hZall_fin : Z_all.Finite := hZ_fin.union (hZdp_fin.subset Set.sdiff_subset)
  have ha_Zall : a_r ∉ Z_all := fun h => by
    rcases h with h1 | h2
    · exact ha_Z h1
    · exact h2.2 rfl
  obtain ⟨c, hsc_lt1, hβ_lens, hβ_int, hβ_avoid⟩ :=
    exists_clean_guiding_slope_in_parabLens ha_int hZall_fin ha_Zall
  have hL_pos : 0 < a_r 1 - (a_r 0 ^ 2 - 1) := by linarith [ha_int.2.1]
  have hβ_lt_top : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) 1 <
        1 - (parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) 0 ^ 2 := fun τ hτ => by
    rcases eq_or_lt_of_le hτ.1 with rfl | hτpos
    · simp only [parabGuidingArcDiffeo, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero, mul_one, add_zero, zero_mul]
      have hsq : (a_r 0 + c) ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (a_r 0 + c), hsc_lt1]
      linarith
    · exact (hβ_int τ ⟨hτpos, hτ.2⟩).2.2
  let T_arc4 : Euc4 → Euc4 := fig15_9ArcMap4D (a_r 0) (a_r 1) c
  let T_arc4Inv : Euc4 → Euc4 := fig15_9ArcMap4DInv (a_r 0) (a_r 1) c
  let E_raw : Euc4 → M := W.Ψ_W ∘ T_arc4
  let U_raw : Set Euc4 := T_arc4 ⁻¹' Metric.thickening W.r_W parabLens4D
  have hUraw_open : IsOpen U_raw :=
    Metric.isOpen_thickening.preimage (fig15_9ArcMap4D_contDiff (a_r 0) (a_r 1) c).continuous
  let K_seg : Set Euc4 := (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1
  have hKseg_cpt : IsCompact K_seg :=
    isCompact_Icc.image (by
      have h1 : ContDiff ℝ ∞ (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
        fin_cases k <;> [exact contDiff_const; exact contDiff_const; exact contDiff_id; exact contDiff_const]
      exact h1.continuous)
  have hT_seg_eq : ∀ τ : ℝ, T_arc4 (WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) =
      WithLp.toLp 2 ![(0 : ℝ), (parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) 0,
        (parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) 1, 0] := fun τ => by
    ext k; fin_cases k <;> simp [T_arc4, fig15_9ArcMap4D]
  have hKseg_sub : K_seg ⊆ U_raw := by
    rintro _ ⟨τ, hτ, rfl⟩
    change T_arc4 (WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) ∈ Metric.thickening W.r_W parabLens4D
    rw [hT_seg_eq τ]
    exact Metric.self_subset_thickening W.hrW_pos parabLens4D
      ⟨by simp, by simp, (hβ_lens τ hτ).1, (hβ_lens τ hτ).2.1, (hβ_lens τ hτ).2.2⟩
  have hEraw_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_raw U_raw :=
    W.contMDiffOn_Ψ.comp (fig15_9ArcMap4D_contDiff (a_r 0) (a_r 1) c).contMDiff.contMDiffOn fun _ hz => hz
  have hEraw_bij : ∀ z ∈ U_raw, Function.Bijective (fderiv ℝ (chartAt Euc4 (E_raw z) ∘ E_raw) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (W.Ψ_W (T_arc4 z)) ∘ W.Ψ_W) (T_arc4 z) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (W.Ψ_W (T_arc4 z))) (W.Ψ_W (T_arc4 z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (W.contMDiffOn_Ψ.contMDiffAt
        (Metric.isOpen_thickening.mem_nhds hz)))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ T_arc4 z := (fig15_9ArcMap4D_contDiff (a_r 0) (a_r 1) c).differentiable (by simp) z
    have hcomp : fderiv ℝ (chartAt Euc4 (E_raw z) ∘ E_raw) z =
        (fderiv ℝ (chartAt Euc4 (W.Ψ_W (T_arc4 z)) ∘ W.Ψ_W) (T_arc4 z)).comp (fderiv ℝ T_arc4 z) :=
      (hd1.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv
    rw [hcomp]
    exact (W.bij_fderiv_Ψ (T_arc4 z) hz).comp (fig15_9ArcMap4D_bijective_fderiv hL_pos c z)
  have hβ_ne_br : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ≠ b_r := fun τ hτ heq => by
    apply hβ_avoid τ hτ
    right
    refine ⟨⟨(b_r, a_r), ⟨parabLensInt2D_subset_parabLens2D hb_int,
      parabLensInt2D_subset_parabLens2D ha_int, hab_ne.symm, hab_eq.symm⟩, heq.symm⟩, ?_⟩
    rw [heq]; exact hab_ne.symm
  have hEraw_inj_seg : Set.InjOn E_raw K_seg := by
    rintro _ ⟨τ₁, hτ₁, rfl⟩ _ ⟨τ₂, hτ₂, rfl⟩ hEq12
    have hW12 : W.wCore (parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₁])) =
        W.wCore (parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₂])) := by
      simpa [E_raw, FramedWhitneyDiscOnCollar4D.wCore, hT_seg_eq] using hEq12
    have hp_eq : parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₁]) =
        parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₂]) := by
      by_contra hne
      by_cases ha1 : parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₁]) = a_r
      · have hne2 : parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₂]) ≠ a_r := fun h => hne (ha1.trans h.symm)
        exact hβ_avoid τ₂ hτ₂ (Or.inr ⟨⟨(_, _), ⟨hβ_lens τ₂ hτ₂, hβ_lens τ₁ hτ₁, Ne.symm hne, hW12.symm⟩, rfl⟩, hne2⟩)
      · exact hβ_avoid τ₁ hτ₁ (Or.inr ⟨⟨(_, _), ⟨hβ_lens τ₁ hτ₁, hβ_lens τ₂ hτ₂, hne, hW12⟩, rfl⟩, ha1⟩)
    have h1 := congrArg (parabGuidingArcDiffeoInv (a_r 0) (a_r 1) c) hp_eq
    rw [parabGuidingArcDiffeo_left_inv hL_pos c, parabGuidingArcDiffeo_left_inv hL_pos c] at h1
    have hτ_eq : τ₁ = τ₂ := congrArg (fun v : Euc 2 => v 1) h1
    rw [hτ_eq]
  -- Step 2: Maximal-atlas chart `e_arc` on `E_raw '' thickening ρ_inj K_seg`!
  obtain ⟨ρ_inj, hρinj_pos, hρinj_sub, hρinj_inj⟩ :=
    exists_thickening_injOn_of_compact_injOn_immersion hUraw_open hKseg_cpt hKseg_sub hEraw_sm hEraw_bij hEraw_inj_seg
  obtain ⟨e_arc, hearc_max, hearc_src, hearc_tgt, hearc_symm, hearc_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_thickening
      (hEraw_sm.mono hρinj_sub) hρinj_inj (fun z hz => hEraw_bij z (hρinj_sub hz))
  -- Step 3: Pull the `b_r`-sheet of `W.wCore` into `e_arc`!
  -- First pick `r_b0 > 0` so `closedBall b_r r_b0` stays strictly inside `parabLensInt2D`,
  -- strictly inside `lensInnerMap W.ε '' ball 0 (1 - W.ε^2 / 8)`, strictly disjoint from
  -- `T_arc4 '' thickening ρ_inj K_seg`? Wait: `b_r ∉ T_arc4 '' K_seg`, so shrink `ρ_inj` FIRST if needed!
  have hb_not_Kseg : WithLp.toLp 2 ![(0 : ℝ), b_r 0, b_r 1, 0] ∉ T_arc4 '' K_seg := by
    rintro ⟨_, ⟨τ, hτ, rfl⟩, hEq⟩
    rw [hT_seg_eq τ] at hEq
    apply hβ_ne_br τ hτ
    ext i; fin_cases i
    · simpa using congrArg (fun x : Euc4 => x 1) hEq
    · simpa using congrArg (fun x : Euc4 => x 2) hEq
  have hT_Kseg_cpt : IsCompact (T_arc4 '' K_seg) :=
    hKseg_cpt.image (fig15_9ArcMap4D_contDiff (a_r 0) (a_r 1) c).continuous
  obtain ⟨r_b0, hrb0_pos, hrb0_sub⟩ : ∃ r_b0 > 0,
      Metric.closedBall b_r r_b0 ⊆ parabLensInt2D ∧
      Metric.closedBall b_r r_b0 ⊆ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) ∧
      (∀ u ∈ Metric.closedBall b_r r_b0, ∀ v ∈ Metric.closedBall b_r r_b0, W.wCore u = W.wCore v → u = v) ∧
      (∀ u ∈ Metric.closedBall b_r r_b0, u ≠ b_r → u ∉ Z_dp ∧ u ∉ Z_W) ∧
      Disjoint ((fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) '' Metric.closedBall b_r r_b0)
        (T_arc4 '' K_seg) ∧
      (∀ u ∈ Metric.closedBall b_r r_b0, W.wCore u ∉ K_avoid) := by
    have hinner_open : IsOpen (lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)) := by
      have h1 : ContDiffOn ℝ ∞ (lensInnerMap W.ε) {q : Euc 2 | q 0 ^ 2 < 1 + W.ε ^ 2} :=
        lensInnerMap_contDiffOn W.hε_pos
      have hball_sub : Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) ⊆ {q : Euc 2 | q 0 ^ 2 < 1 + W.ε ^ 2} := by
        intro q hq
        have hqn : ‖q‖ < 1 := (mem_ball_zero_iff.mp hq).trans (by nlinarith [W.hε_pos])
        have hq0 : |q 0| < 1 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q (0 : Fin 2)) hqn
        change q 0 ^ 2 < 1 + W.ε ^ 2
        rw [← sq_abs]; nlinarith [abs_nonneg (q 0), W.hε_pos]
      have hε1 : W.ε < 1 := lt_of_le_of_lt (W.hε_le.trans (min_le_right _ _)) (by norm_num)
      have hbij : ∀ q ∈ Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8),
          Function.Bijective (fderiv ℝ (lensInnerMap W.ε) q) := fun q hq => by
        have hqn : ‖q‖ < 1 := (mem_ball_zero_iff.mp hq).trans (by nlinarith [W.hε_pos])
        have hq0 : |q 0| < 1 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q (0 : Fin 2)) hqn
        have hq0_sq : q 0 ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0)]
        exact lensInnerMap_bijective_fderiv W.hε_pos hε1 (hball_sub hq)
          (by rw [mul_pow]; nlinarith [sq_nonneg (1 - W.ε), W.hε_pos, hε1, sq_nonneg (q 0)])
      have hopen : IsOpenMap (fun q : Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) => lensInnerMap W.ε q.1) := by
        -- Use openness via local diffeomorphism on each ball point:
        intro U hU
        rw [isOpen_iff_mem_nhds]
        rintro _ ⟨⟨q, hq⟩, hqU, rfl⟩
        obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.mp hU
        have hcd_q : ContDiffAt ℝ ∞ (lensInnerMap W.ε) q :=
          h1.contDiffAt ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const).mem_nhds (hball_sub hq))
        let L_q : Euc 2 ≃L[ℝ] Euc 2 :=
          ContinuousLinearEquiv.ofBijective (fderiv ℝ (lensInnerMap W.ε) q)
            (LinearMap.ker_eq_bot.mpr (hbij q hq).1) (LinearMap.range_eq_top.mpr (hbij q hq).2)
        have hsd_q : HasStrictFDerivAt (lensInnerMap W.ε) (L_q : Euc 2 →L[ℝ] Euc 2) q :=
          hcd_q.hasStrictFDerivAt (by simp)
        have hnhds := hsd_q.map_nhds_eq_of_equiv
        have hmem : V ∩ Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) ∈ 𝓝 q :=
          (hVo.inter Metric.isOpen_ball).mem_nhds ⟨by simpa [← hVU] using hqU, hq⟩
        have him : lensInnerMap W.ε '' (V ∩ Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)) ∈ 𝓝 (lensInnerMap W.ε q) := by
          rw [← hnhds]; exact Filter.image_mem_map hmem
        refine Filter.mem_of_superset him ?_
        rintro _ ⟨x, ⟨hxV, hxB⟩, rfl⟩
        exact ⟨⟨x, hxB⟩, by rw [← hVU]; exact hxV, rfl⟩
      have hEq_rng : Set.range (fun q : Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) => lensInnerMap W.ε q.1) =
          lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) := by ext x; simp
      rw [← hEq_rng]; simpa [Set.image_univ] using hopen _ isOpen_univ
    have hZ_cl : IsClosed ((Z_dp ∪ Z_W) \ {b_r}) :=
      ((hZdp_fin.union hZ_fin).subset Set.sdiff_subset).isClosed
    have hnotZ : b_r ∉ (Z_dp ∪ Z_W) \ {b_r} := fun h => h.2 rfl
    have hcore_sm_b : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore b_r :=
      (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening W.hrW_pos parabLens4D
          ⟨by simp, by simp, hb_int.1.le, hb_int.2.1.le, hb_int.2.2.le⟩))).comp b_r
        close3_embed24_contDiff.contMDiff.contMDiffAt
    have hK_not_b : W.wCore b_r ∉ K_avoid := fun hK =>
      hb_Z (hK_disj_W b_r (parabLensInt2D_subset_parabLens2D hb_int) hb_int.2.2 hK)
    let O_b : Set (Euc 2) :=
      parabLensInt2D ∩ (lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)) ∩
        ((Z_dp ∪ Z_W) \ {b_r})ᶜ ∩
        ((fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ⁻¹' (T_arc4 '' K_seg)ᶜ)
    have hOb_open : IsOpen O_b :=
      ((isOpen_parabLensInt2D.inter hinner_open).inter hZ_cl.isOpen_compl).inter
        (hT_Kseg_cpt.isClosed.isOpen_compl.preimage close3_embed24_contDiff.continuous)
    have hb_Ob : b_r ∈ O_b := ⟨⟨⟨hb_int, hb_inner⟩, hnotZ⟩, hb_not_Kseg⟩
    obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hOb_open.mem_nhds hb_Ob)
        (hcore_sm_b.continuousAt.preimage_mem_nhds (hK_cl.isOpen_compl.mem_nhds hK_not_b)))
    refine ⟨r1 / 2, half_pos hr1_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; exact (hr1_sub (Metric.closedBall_subset_ball (half_lt_self hr1_pos) hu)).1.1.1.1
    · intro u hu; exact (hr1_sub (Metric.closedBall_subset_ball (half_lt_self hr1_pos) hu)).1.1.1.2
    · intro u hu v hv hEq
      by_contra hne
      have huO := (hr1_sub (Metric.closedBall_subset_ball (half_lt_self hr1_pos) hu)).1
      have hvO := (hr1_sub (Metric.closedBall_subset_ball (half_lt_self hr1_pos) hv)).1
      by_cases hub : u = b_r
      · subst hub
        exact hvO.1.2 ⟨Or.inl ⟨(v, u), ⟨parabLensInt2D_subset_parabLens2D hvO.1.1.1,
          parabLensInt2D_subset_parabLens2D hb_int, Ne.symm hne, hEq.symm⟩, rfl⟩, Ne.symm hne⟩
      · exact huO.1.2 ⟨Or.inl ⟨(u, v), ⟨parabLensInt2D_subset_parabLens2D huO.1.1.1,
          parabLensInt2D_subset_parabLens2D hvO.1.1.1, hne, hEq⟩, rfl⟩, hub⟩
    · intro u hu hne
      have huO := (hr1_sub (Metric.closedBall_subset_ball (half_lt_self hr1_pos) hu)).1.1.2
      exact ⟨fun h => huO ⟨Or.inl h, hne⟩, fun h => huO ⟨Or.inr h, hne⟩⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hK
      exact (hr1_sub (Metric.closedBall_subset_ball (half_lt_self hr1_pos) hu)).1.2 hK
    · intro u hu
      exact (hr1_sub (Metric.closedBall_subset_ball (half_lt_self hr1_pos) hu)).2
  -- Shrink `ρ_inj` if needed so `T_arc4 '' thickening ρ_inj K_seg` is disjoint from `{0} × closedBall b_r r_b0 × {0}`!
  have hT_th_disj_b : ∃ ρ_inj' > 0, ρ_inj' ≤ ρ_inj ∧
      Disjoint ((fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) '' Metric.closedBall b_r r_b0)
        (T_arc4 '' Metric.thickening ρ_inj' K_seg) := by
    have hCb_cpt : IsCompact ((fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) '' Metric.closedBall b_r r_b0) :=
      (isCompact_closedBall b_r r_b0).image close3_embed24_contDiff.continuous
    have hpre_open : IsOpen (T_arc4 ⁻¹' ((fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) '' Metric.closedBall b_r r_b0)ᶜ) :=
      hCb_cpt.isClosed.isOpen_compl.preimage (fig15_9ArcMap4D_contDiff (a_r 0) (a_r 1) c).continuous
    have hKseg_pre : K_seg ⊆ T_arc4 ⁻¹' ((fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) '' Metric.closedBall b_r r_b0)ᶜ := by
      intro z hz hmem
      exact Set.disjoint_left.mp hrb0_sub.2.2.2.2.1 hmem ⟨z, hz, rfl⟩
    obtain ⟨ρ1, hρ1_pos, hρ1_sub⟩ := hKseg_cpt.exists_thickening_subset_open hpre_open hKseg_pre
    refine ⟨min ρ_inj ρ1, lt_min hρinj_pos hρ1_pos, min_le_left _ _, ?_⟩
    rw [Set.disjoint_left]
    rintro x hx ⟨z, hz, rfl⟩
    exact hρ1_sub (Metric.thickening_mono (min_le_right _ _) K_seg hz) hx
  obtain ⟨ρ_inj', hρinj'_pos, hρinj'_le, hCb_disj_T⟩ := hT_th_disj_b
  -- Restrict `e_arc` domain to `ρ_inj'`:
  have hρinj'_sub : Metric.thickening ρ_inj' K_seg ⊆ U_raw :=
    (Metric.thickening_mono hρinj'_le K_seg).trans hρinj_sub
  have hρinj'_inj : Set.InjOn E_raw (Metric.thickening ρ_inj' K_seg) :=
    hρinj_inj.mono (Metric.thickening_mono hρinj'_le K_seg)
  -- Local `C^∞` map `f_S : Euc 2 → M` agreeing with `W.wCore` on `ball b_r r_b0`!
  -- Extend `W.wCore` smoothly globally to `f_S : Euc 2 → M` by clamping into `ball b_r r_b0`:
  let clampB : Euc 2 → Euc 2 := fun u => b_r + smoothClamp2DR (r_b0 / 2) (u - b_r)
  have hclampB_cd : ContDiff ℝ ∞ clampB :=
    contDiff_const.add ((smoothClamp2DR_contDiff (r_b0 / 2)).comp (contDiff_id.sub contDiff_const))
  have hclampB_in : ∀ u : Euc 2, clampB u ∈ Metric.ball b_r r_b0 := fun u => by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : clampB u - b_r = smoothClamp2DR (r_b0 / 2) (u - b_r) := by dsimp [clampB]; abel
    rw [h1]; exact (smoothClamp2DR_norm_lt (half_pos hrb0_pos) _).trans_eq (by ring)
  have hclampB_eq : ∀ u ∈ Metric.closedBall b_r (r_b0 / 2), clampB u = u := fun u hu => by
    dsimp only [clampB]
    rw [smoothClamp2DR_eq_self (half_pos hrb0_pos) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)]
    abel
  let f_S : Euc 2 → M := fun u => W.wCore (clampB u)
  have hfS_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_S := by
    have h24 : ContDiff ℝ ∞ (fun u : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), clampB u 0, clampB u 1, 0]) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hclampB_cd
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hclampB_cd
      · exact contDiff_const
    exact W.contMDiffOn_Ψ.comp_contMDiff h24.contMDiff fun u => by
      have hp := hrb0_sub.1 (Metric.ball_subset_closedBall (hclampB_in u))
      exact Metric.self_subset_thickening W.hrW_pos parabLens4D
        ⟨by simp, by simp, hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hfS_eq_on : ∀ u ∈ Metric.closedBall b_r (r_b0 / 2), f_S u = W.wCore u := fun u hu => by
    dsimp only [f_S]; rw [hclampB_eq u hu]
  have hfS_ev : f_S =ᶠ[𝓝 b_r] W.wCore := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hrb0_pos))] with u hu
    exact hfS_eq_on u (Metric.ball_subset_closedBall hu)
  have htr_fS : IsManifoldTransverseAt 4 W.wCore f_S a_r b_r := by
    have htr0 := W.core_self_transv a_r (parabLensInt2D_subset_parabLens2D ha_int)
      b_r (parabLensInt2D_subset_parabLens2D hb_int) hab_ne
    unfold IsManifoldTransverseAt at htr0 ⊢
    intro hEq
    have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hfS_ev.fun_comp (chartAt Euc4 (W.wCore a_r)))
    dsimp only
    rw [hfd]
    exact htr0 (by rwa [hfS_ev.eq_of_nhds] at hEq)
  -- Step 4: Set up `e_arc`, `u_inv`, `g₀_loc`, `g₂_loc`, `H_str`, `E_q`, `Φ15`, `Ψ_q`!
  obtain ⟨e_a, hea_max, hea_src, hea_tgt, hea_symm, hea_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_thickening
      (hEraw_sm.mono hρinj'_sub) hρinj'_inj (fun z hz => hEraw_bij z (hρinj'_sub hz))
  let z_top : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0]
  have hztop_seg : z_top ∈ K_seg := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hztop_th : z_top ∈ Metric.thickening ρ_inj' K_seg := Metric.self_subset_thickening hρinj'_pos K_seg hztop_seg
  have hEraw_ztop : E_raw z_top = W.wCore a_r := by
    change W.Ψ_W (T_arc4 z_top) = W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), a_r 0, a_r 1, 0])
    rw [hT_seg_eq 1]; congr 1; ext k; fin_cases k <;> simp [parabGuidingArcDiffeo]
  have hEq_fS : W.wCore a_r = f_S b_r := hab_eq.trans (hfS_eq_on b_r (Metric.mem_closedBall_self (half_pos hrb0_pos).le)).symm
  have hfb_src : f_S b_r ∈ e_a.source := by
    rw [hea_src, ← hEq_fS, ← hEraw_ztop]; exact ⟨z_top, hztop_th, rfl⟩
  let S_loc : Euc 2 → Euc4 := e_a ∘ f_S
  let U_S : Set (Euc 2) := f_S ⁻¹' e_a.source
  have hUS_open : IsOpen U_S := e_a.open_source.preimage hfS_sm.continuous
  have hSloc_cd_on : ContDiffOn ℝ ∞ S_loc U_S := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_of_mem_maximalAtlas hea_max).comp hfS_sm.contMDiffOn fun _ hu => hu
  have hSloc_cd : ContDiffAt ℝ ∞ S_loc b_r := hSloc_cd_on.contDiffAt (hUS_open.mem_nhds hfb_src)
  have hSloc_br : S_loc b_r = z_top := by
    change e_a (f_S b_r) = z_top; rw [← hEq_fS, ← hEraw_ztop]; exact hea_apply z_top hztop_th
  let T_2d : Euc 2 → Euc 2 := parabGuidingArcDiffeo (a_r 0) (a_r 1) c
  have hT2d_01 : T_2d (WithLp.toLp 2 ![(0 : ℝ), 1]) = a_r := by ext k; fin_cases k <;> simp [T_2d, parabGuidingArcDiffeo]
  have hW_sm_ar : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore a_r := by
    have h1 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)).contMDiff
      fin_cases k <;> [exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff;
        exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const]
    exact (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening W.hrW_pos parabLens4D
        ⟨by simp, by simp, ha_int.1.le, ha_int.2.1.le, ha_int.2.2.le⟩))).comp a_r h1.contMDiffAt
  have htr_arc := transverse_in_chart_of_IsManifoldTransverseAt hW_sm_ar hfS_sm.contMDiffAt hEq_fS htr_fS
    hea_max (hEq_fS ▸ hfb_src) hT2d_01 (parabGuidingArcDiffeo_contDiff (a_r 0) (a_r 1) c).contDiffAt
    (parabGuidingArcDiffeo_bijective_fderiv hL_pos c (WithLp.toLp 2 ![(0 : ℝ), 1]))
  have hW_arc_ev : (e_a ∘ W.wCore ∘ T_2d) =ᶠ[𝓝 (WithLp.toLp 2 ![(0 : ℝ), 1])]
      (fun w : Euc 2 => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) := by
    have hcd : ContDiff ℝ ∞ (fun w : Euc 2 => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff; exact contDiff_const;
        exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const]
    filter_upwards [hcd.continuous.continuousAt.preimage_mem_nhds
      (by simpa [z_top] using Metric.isOpen_thickening.mem_nhds hztop_th)] with w hw
    have hEq_w : W.wCore (T_2d w) = E_raw (WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) := rfl
    change e_a (W.wCore (T_2d w)) = WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]
    rw [hEq_w, hea_apply _ hw]
  rw [hW_arc_ev.fderiv_eq] at htr_arc
  let π₁₃ : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![S_loc u 1, S_loc u 3]
  have hπ₁₃_cd_on : ContDiffOn ℝ ∞ π₁₃ U_S := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp_contDiffOn hSloc_cd_on)
    have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp_contDiffOn hSloc_cd_on)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun k => by fin_cases k; exact h1; exact h3)
  have hπ₁₃_zero : π₁₃ b_r = 0 := by ext i; fin_cases i <;> simp [π₁₃, hSloc_br, z_top]
  have hπ₁₃_bij : Function.Bijective (fderiv ℝ π₁₃ b_r) :=
    bijective_proj13_of_transverse_02 (hSloc_cd.differentiableAt (by simp)) htr_arc
  obtain ⟨r_u1, r_v, u_inv, hru1_pos, hru1_le, hrv_pos, huinv_cd, huinv_0, huinv_maps, huinv_right,
    huinv_left, hπ13_inj, hdet_ne, hdet_const⟩ :=
    exists_local_inverse_2d_with_const_det_sign (half_pos hrb0_pos) hUS_open hfb_src hπ₁₃_cd_on hπ₁₃_zero hπ₁₃_bij
  -- Far part of `W.wCore`: EXCLUDE `ball b_r (r_u1 / 2)` as well as `T_arc4 '' thickening ρ_inj' K_seg`!
  let K_Wfar : Set (Euc 2) :=
    parabLens2D ∩
      ((fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ⁻¹' (T_arc4 '' Metric.thickening ρ_inj' K_seg)ᶜ) ∩
      (Metric.ball b_r (r_u1 / 2))ᶜ
  have hT_th_open : IsOpen (T_arc4 '' Metric.thickening ρ_inj' K_seg) := by
    have hEq_im : T_arc4 '' Metric.thickening ρ_inj' K_seg = T_arc4Inv ⁻¹' Metric.thickening ρ_inj' K_seg := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩; simpa [T_arc4, T_arc4Inv, fig15_9ArcMap4D_left_inv hL_pos c] using hz
      · intro hx; exact ⟨T_arc4Inv x, hx, fig15_9ArcMap4D_right_inv hL_pos c x⟩
    rw [hEq_im]; exact Metric.isOpen_thickening.preimage (fig15_9ArcMap4DInv_contDiff (a_r 0) (a_r 1) c).continuous
  have hKWfar_cpt : IsCompact K_Wfar := isCompact_parabLens2D.of_isClosed_subset
    ((isCompact_parabLens2D.isClosed.inter (hT_th_open.isClosed_compl.preimage close3_embed24_contDiff.continuous)).inter
      Metric.isOpen_ball.isClosed_compl)
    (Set.inter_subset_left.trans Set.inter_subset_left)
  have hWcore_cont : ContinuousOn W.wCore parabLens2D :=
    W.contMDiffOn_Ψ.continuousOn.comp close3_embed24_contDiff.continuous.continuousOn fun p hp =>
      Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨by simp, by simp, hp.1, hp.2.1, hp.2.2⟩
  have hKWfar_img_cl : IsClosed (W.wCore '' K_Wfar) :=
    (hKWfar_cpt.image_of_continuousOn (hWcore_cont.mono (Set.inter_subset_left.trans Set.inter_subset_left))).isClosed
  have hfb_not_far : f_S b_r ∉ W.wCore '' K_Wfar := by
    rintro ⟨p, ⟨⟨hpL, hpFar⟩, hpNotB⟩, hWeq⟩
    rw [← hEq_fS] at hWeq
    have hp_ab : p = a_r ∨ p = b_r := by
      by_contra hneither; push Not at hneither
      exact hNoTriple a_r (parabLensInt2D_subset_parabLens2D ha_int)
        b_r (parabLensInt2D_subset_parabLens2D hb_int) p hpL
        hab_ne (Ne.symm hneither.1) (Ne.symm hneither.2) hab_eq hWeq.symm
    rcases hp_ab with rfl | rfl
    · apply hpFar
      refine ⟨z_top, hztop_th, ?_⟩
      rw [hT_seg_eq 1]; ext k; fin_cases k <;> simp [parabGuidingArcDiffeo]
    · exact hpNotB (Metric.mem_ball_self (half_pos hru1_pos))
  obtain ⟨r_u2, hru2_pos, hru2_sub⟩ := Metric.mem_nhds_iff.mp
    (hfS_sm.continuous.continuousAt.preimage_mem_nhds
      ((e_a.open_source.inter hKWfar_img_cl.isOpen_compl).mem_nhds ⟨hfb_src, hfb_not_far⟩))
  let r_u : ℝ := min (r_u1 / 2) (r_u2 / 2)
  have hru_pos : 0 < r_u := lt_min (half_pos hru1_pos) (half_pos hru2_pos)
  have hru_le1 : r_u ≤ r_u1 := (min_le_left _ _).trans (half_le_self hru1_pos.le)
  have hru_le_b02 : r_u ≤ r_b0 / 2 := hru_le1.trans hru1_le
  have hru_lt_b0 : r_u < r_b0 := lt_of_le_of_lt hru_le_b02 (half_lt_self hrb0_pos)
  have hfu_cl_good : ∀ u ∈ Metric.closedBall b_r r_u, f_S u ∈ e_a.source ∧ f_S u ∉ W.wCore '' K_Wfar := fun u hu =>
    hru2_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hru2_pos))))
  have hfu_hits_W_only_br : ∀ u ∈ Metric.closedBall b_r r_u, ∀ p ∈ parabLens2D,
      p ∉ Metric.ball b_r (r_u1 / 2) → f_S u = W.wCore p → u = b_r := by
    intro u hu p hpL hpNB hWeq
    have hp_in : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ T_arc4 '' Metric.thickening ρ_inj' K_seg := by
      by_contra hnot; exact (hfu_cl_good u hu).2 ⟨p, ⟨⟨hpL, hnot⟩, hpNB⟩, hWeq.symm⟩
    rcases hp_in with ⟨z, hz_th, hz_eq⟩
    have hz1 : z 1 = 0 := by have := congrArg (fun x : Euc4 => x 3) hz_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
    have hz3 : z 3 = 0 := by have := congrArg (fun x : Euc4 => x 0) hz_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
    have hS_eq : S_loc u = z := by
      change e_a (f_S u) = z; rw [hWeq]
      have hWp : W.wCore p = E_raw z := by
        change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = W.Ψ_W (T_arc4 z); rw [hz_eq]
      rw [hWp, hea_apply z hz_th]
    have hπ_eq : π₁₃ u = π₁₃ b_r := by
      rw [hπ₁₃_zero]; ext i; fin_cases i <;> simp [π₁₃, hS_eq, hz1, hz3]
    exact hπ13_inj (Metric.closedBall_subset_closedBall hru_le1 hu) (Metric.mem_closedBall_self hru1_pos.le) hπ_eq
  -- Step 5: Straightening `g₀_loc`, `g₂_loc`, `H_str`, `E_q`, `Φ15`, `Ψ_q`!
  let g₀_loc : Euc 2 → ℝ := fun v => S_loc (u_inv v) 0
  let g₂_loc : Euc 2 → ℝ := fun v => S_loc (u_inv v) 2 - 1
  have hSloc_cd_ball : ∃ r_v1 > 0, r_v1 ≤ r_v ∧
      ContDiffOn ℝ ∞ g₀_loc (Metric.ball (0 : Euc 2) r_v1) ∧
      ContDiffOn ℝ ∞ g₂_loc (Metric.ball (0 : Euc 2) r_v1) := by
    have huinv_cont0 : ContinuousAt u_inv 0 :=
      huinv_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv_pos))
    obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.mem_nhds_iff.mp
      (huinv_cont0.preimage_mem_nhds (by rw [huinv_0]; exact hUS_open.mem_nhds hfb_src))
    let r_v1 : ℝ := min r_v r1
    refine ⟨r_v1, lt_min hrv_pos hr1_pos, min_le_left _ _, ?_, ?_⟩
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp_contDiffOn
        (hSloc_cd_on.comp (huinv_cd.mono (Metric.ball_subset_ball (min_le_left _ _)))
          fun v hv => hr1_sub (Metric.ball_subset_ball (min_le_right _ _) hv))
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp_contDiffOn
        (hSloc_cd_on.comp (huinv_cd.mono (Metric.ball_subset_ball (min_le_left _ _)))
          fun v hv => hr1_sub (Metric.ball_subset_ball (min_le_right _ _) hv))).sub contDiffOn_const
  obtain ⟨r_v1, hrv1_pos, hrv1_le, hg0_cd, hg2_cd⟩ := hSloc_cd_ball
  have hg0_zero : g₀_loc 0 = 0 := by simp [g₀_loc, huinv_0, hSloc_br, z_top]
  have hg2_zero : g₂_loc 0 = 0 := by simp [g₂_loc, huinv_0, hSloc_br, z_top]
  obtain ⟨M_tr, hMtr_pos, hMtr_bd⟩ := exists_bound_deriv_smoothTransition
  -- Far `parabSheetF` outside `T_arc4 '' thickening ρ_inj' K_seg`:
  let K_Ffar : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + W.r_top / 8 ∧ |q 1| ≤ W.r_top / 8 ∧
    parabSheetF q ∉ T_arc4 '' Metric.thickening ρ_inj' K_seg}
  have hKFfar_cpt : IsCompact K_Ffar := by
    let B_F : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + W.r_top / 8 ∧ |q 1| ≤ W.r_top / 8}
    have hBF_cpt : IsCompact B_F := (isCompact_closedBall (0 : Euc 2) (2 + W.r_top)).of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
      (fun q hq => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h0 : q 0 ^ 2 ≤ (1 + W.r_top / 8) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0), W.hrtop_pos]) hq.1
        have h1 : q 1 ^ 2 ≤ (W.r_top / 8) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1), W.hrtop_pos]) hq.2
        nlinarith [norm_nonneg q, W.hrtop_pos])
    refine hBF_cpt.of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const).inter
          (hT_th_open.isClosed_compl.preimage parabSheetF_contDiff.continuous)))
      (fun q hq => ⟨hq.1, hq.2.1⟩)
  have hF_in_th : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      parabSheetF q ∈ Metric.thickening W.r_top parabLensBdry4D := fun q hq0 hq1 => by
    let s_cl : ℝ := max (-1) (min 1 (q 0))
    have hscl_abs : |s_cl| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hscl_diff : |q 0 - s_cl| ≤ W.r_top / 8 := by
      rcases abs_le.mp hq0 with ⟨hlo, hhi⟩
      by_cases h1 : q 0 ≤ -1
      · have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [this, abs_of_nonpos (by linarith)]; linarith
      · by_cases h2 : 1 ≤ q 0
        · have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
          rw [this, abs_of_nonneg (by linarith)]; linarith
        · push Not at h1 h2
          have : s_cl = q 0 := by dsimp [s_cl]; rw [min_eq_right h2.le, max_eq_right h1.le]
          rw [this, sub_self, abs_zero]; linarith [W.hrtop_pos]
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0],
      ⟨rfl, rfl, hscl_abs, Or.inl rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖parabSheetF q - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]‖ ^ 2 =
        (q 0 - s_cl) ^ 2 + (q 0 ^ 2 - s_cl ^ 2) ^ 2 + q 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [parabSheetF, Real.norm_eq_abs, sq_abs]
    have hsum_le : |q 0 + s_cl| ≤ 3 := by
      have : W.r_top < 1 := by linarith [W.hrtop_lt, W.hlam_lt]
      exact (abs_add_le (q 0) s_cl).trans (by linarith [hq0, hscl_abs])
    have hsq_diff : |q 0 ^ 2 - s_cl ^ 2| ≤ 3 * (W.r_top / 8) := by
      rw [show q 0 ^ 2 - s_cl ^ 2 = (q 0 + s_cl) * (q 0 - s_cl) by ring, abs_mul]
      exact mul_le_mul hsum_le hscl_diff (abs_nonneg _) (by norm_num)
    have h1 : (q 0 - s_cl) ^ 2 ≤ (W.r_top / 8) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0 - s_cl), W.hrtop_pos]) hscl_diff
    have h2 : (q 0 ^ 2 - s_cl ^ 2) ^ 2 ≤ (3 * (W.r_top / 8)) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0 ^ 2 - s_cl ^ 2), W.hrtop_pos]) hsq_diff
    have h3 : q 1 ^ 2 ≤ (W.r_top / 8) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1), W.hrtop_pos]) hq1
    nlinarith [norm_nonneg (parabSheetF q - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]), W.hrtop_pos]
  have hbdry_sub_lens : parabLensBdry4D ⊆ parabLens4D := fun x hx =>
    ⟨hx.1, hx.2.1, hx.2.2.1,
      hx.2.2.2.elim (fun h => h.symm.le) (fun h => by rw [h]; nlinarith [sq_abs (x 1), abs_nonneg (x 1), hx.2.2.1]),
      hx.2.2.2.elim (fun h => by rw [h]; nlinarith [sq_abs (x 1), abs_nonneg (x 1), hx.2.2.1]) (fun h => h.le)⟩
  have hF_in_thW : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      parabSheetF q ∈ Metric.thickening W.r_W parabLens4D := fun q hq0 hq1 =>
    Metric.thickening_mono W.hrtop_le _ (Metric.thickening_subset_of_subset W.r_top hbdry_sub_lens (hF_in_th q hq0 hq1))
  have hF_eq_Ψ : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      Φ_col (parabSheetF q) = W.Ψ_W (parabSheetF q) := fun q hq0 hq1 => by
    rw [W.eq_topTwist_near_bdry _ (hF_in_th q hq0 hq1)]
    congr 1; have hq_eq : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    rw [hq_eq]; exact (topTwistDiffeo_fixes_parabSheetF W.m (q 0) (q 1)).symm
  have hKFfar_img_cl : IsClosed ((Φ_col ∘ parabSheetF) '' K_Ffar) := by
    have hcont : ContinuousOn (Φ_col ∘ parabSheetF) K_Ffar :=
      (W.contMDiffOn_Ψ.continuousOn.comp parabSheetF_contDiff.continuous.continuousOn
        fun q hq => hF_in_thW q hq.1 hq.2.1).congr fun q hq => hF_eq_Ψ q hq.1 hq.2.1
    exact (hKFfar_cpt.image_of_continuousOn hcont).isClosed
  let U_goodM : Set M := U_nbhd ∩ K_avoidᶜ ∩ (W.wCore '' K_Wfar)ᶜ ∩ ((Φ_col ∘ parabSheetF) '' K_Ffar)ᶜ
  have hUgoodM_open : IsOpen U_goodM :=
    ((hU_open.inter hK_cl.isOpen_compl).inter hKWfar_img_cl.isOpen_compl).inter hKFfar_img_cl.isOpen_compl
  have hKseg_in_UgoodM : K_seg ⊆ U_raw ∩ E_raw ⁻¹' U_goodM := by
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨hKseg_sub ⟨τ, hτ, rfl⟩, ?_⟩
    have hE_eq : E_raw (WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) =
        W.wCore (parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) := by
      change W.Ψ_W (T_arc4 (WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0])) = _; rw [hT_seg_eq τ]; rfl
    rw [Set.mem_preimage, hE_eq]
    have hnotZ : parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∉ Z_W :=
      fun h => hβ_avoid τ hτ (Or.inl h)
    refine ⟨⟨⟨hU_cov_W _ (hβ_lens τ hτ) (hβ_lt_top τ hτ) hnotZ,
      fun hK => hnotZ (hK_disj_W _ (hβ_lens τ hτ) (hβ_lt_top τ hτ) hK)⟩, ?_⟩, ?_⟩
    · rintro ⟨p, ⟨⟨hpL, hpFar⟩, hpNB⟩, hWeq⟩
      have hp_eq : p = parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) := by
        by_contra hne
        by_cases hpa : parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) = a_r
        · rw [hpa] at hWeq
          have hp_b : p = b_r := by
            by_contra hpb
            exact hNoTriple a_r (parabLensInt2D_subset_parabLens2D ha_int)
              b_r (parabLensInt2D_subset_parabLens2D hb_int) p hpL
              hab_ne (fun h => hne (h.symm.trans hpa.symm)) (Ne.symm hpb) hab_eq hWeq.symm
          exact hpNB (hp_b ▸ Metric.mem_ball_self (half_pos hru1_pos))
        · exact hβ_avoid τ hτ (Or.inr ⟨⟨(_, p), ⟨hβ_lens τ hτ, hpL, Ne.symm hne, hWeq.symm⟩, rfl⟩, hpa⟩)
      apply hpFar
      refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0], Metric.self_subset_thickening hρinj'_pos K_seg ⟨τ, hτ, rfl⟩, ?_⟩
      rw [hT_seg_eq τ, ← hp_eq]
    · rintro ⟨q, ⟨hq0, hq1, hqFar⟩, hFeq⟩
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · have hW0 : W.wCore (parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), 0])) =
            Φ_col (parabSheetF (WithLp.toLp 2 ![a_r 0 + c, (0 : ℝ)])) := by
          have h0_eq : WithLp.toLp 2 ![(0 : ℝ),
              (parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), 0])) 0,
              (parabGuidingArcDiffeo (a_r 0) (a_r 1) c (WithLp.toLp 2 ![(0 : ℝ), 0])) 1, 0] =
              parabSheetF (WithLp.toLp 2 ![a_r 0 + c, (0 : ℝ)]) := by
            ext k; fin_cases k <;> simp [parabGuidingArcDiffeo, parabSheetF]
          change W.Ψ_W _ = _; rw [h0_eq]
          exact (hF_eq_Ψ (WithLp.toLp 2 ![a_r 0 + c, (0 : ℝ)]) (by simpa using hsc_lt1.le.trans (by linarith [W.hrtop_pos]))
            (by simpa using div_nonneg W.hrtop_pos.le (by norm_num : (0 : ℝ) ≤ 8))).symm
        have hth1 : parabSheetF q ∈ Metric.thickening ρ_c parabLensBdry4D :=
          Metric.thickening_mono (W.hrtop_le.trans (W.hrW_lt.le.trans (by linarith))) _ (hF_in_th q hq0 hq1)
        have hth2 : parabSheetF (WithLp.toLp 2 ![a_r 0 + c, (0 : ℝ)]) ∈ Metric.thickening ρ_c parabLensBdry4D :=
          Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨rfl, rfl, by simpa [parabSheetF] using hsc_lt1.le, Or.inl (by simp [parabSheetF])⟩
        have hpeq : parabSheetF q = parabSheetF (WithLp.toLp 2 ![a_r 0 + c, (0 : ℝ)]) :=
          hΦ_inj hth1 hth2 (hFeq.trans hW0)
        apply hqFar
        refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0, 0], Metric.self_subset_thickening hρinj'_pos K_seg ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
        rw [hT_seg_eq 0, hpeq]; ext k; fin_cases k <;> simp [parabGuidingArcDiffeo, parabSheetF]
      · exact hnotZ (hF_disj_W _ (hβ_int τ ⟨hτ_pos, hτ.2⟩) q hq0 hq1 hFeq.symm)
  obtain ⟨ρ_good0, hρg0_pos, hρg0_sub⟩ := hKseg_cpt.exists_thickening_subset_open
    (hEraw_sm.continuousOn.isOpen_inter_preimage hUraw_open hUgoodM_open) hKseg_in_UgoodM
  let ρ_good : ℝ := min ρ_inj' ρ_good0
  have hρgood_pos : 0 < ρ_good := lt_min hρinj'_pos hρg0_pos
  have hρgood_le_inj : ρ_good ≤ ρ_inj' := min_le_left _ _
  have hρgood_sub_good : Metric.thickening ρ_good K_seg ⊆ U_raw ∩ E_raw ⁻¹' U_goodM :=
    (Metric.thickening_mono (min_le_right _ _) K_seg).trans hρg0_sub
  have hg02_small : ∀ᶠ v in 𝓝 (0 : Euc 2), |g₀_loc v| < ρ_good / 8 ∧ |g₂_loc v| < min (ρ_good / 8) (1 / (8 * M_tr)) := by
    have hc0 : ContinuousAt g₀_loc 0 := hg0_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv1_pos))
    have hc2 : ContinuousAt g₂_loc 0 := hg2_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv1_pos))
    filter_upwards [(Metric.tendsto_nhds.mp hc0.tendsto) (ρ_good / 8) (by positivity),
      (Metric.tendsto_nhds.mp hc2.tendsto) (min (ρ_good / 8) (1 / (8 * M_tr))) (lt_min (by positivity) (by positivity))] with v hv1 hv2
    simpa [Real.dist_eq, hg0_zero, hg2_zero] using And.intro hv1 hv2
  obtain ⟨ρ_str0, hρstr0_pos, hρstr0_prop⟩ := Metric.mem_nhds_iff.mp hg02_small
  let ρ_str : ℝ := min (r_v1 / 4) (ρ_str0 / 4)
  have hρstr_pos : 0 < ρ_str := lt_min (by positivity) (by positivity)
  have hclamp_in_ball : ∀ v : Euc 2, smoothClamp2DR ρ_str v ∈ Metric.ball (0 : Euc 2) (min r_v1 ρ_str0) := fun v => by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 := smoothClamp2DR_norm_lt hρstr_pos v
    have h2 : ρ_str ≤ r_v1 / 4 := min_le_left _ _
    have h3 : ρ_str ≤ ρ_str0 / 4 := min_le_right _ _
    exact lt_min (by linarith) (by linarith)
  let gt₀ : Euc 2 → ℝ := fun v => g₀_loc (smoothClamp2DR ρ_str v)
  let gt₂ : Euc 2 → ℝ := fun v => g₂_loc (smoothClamp2DR ρ_str v)
  have hgt₀_cd : ContDiff ℝ ∞ gt₀ :=
    hg0_cd.comp_contDiff (smoothClamp2DR_contDiff ρ_str) fun v => Metric.ball_subset_ball (min_le_left _ _) (hclamp_in_ball v)
  have hgt₂_cd : ContDiff ℝ ∞ gt₂ :=
    hg2_cd.comp_contDiff (smoothClamp2DR_contDiff ρ_str) fun v => Metric.ball_subset_ball (min_le_left _ _) (hclamp_in_ball v)
  have hgt_bd : ∀ v : Euc 2, |gt₀ v| < ρ_good / 8 ∧ |gt₂ v| < min (ρ_good / 8) (1 / (8 * M_tr)) := fun v =>
    hρstr0_prop (Metric.ball_subset_ball (min_le_right _ _) (hclamp_in_ball v))
  have hgt₀_eq : ∀ v : Euc 2, ‖v‖ ≤ ρ_str → gt₀ v = g₀_loc v := fun v hv => by
    dsimp only [gt₀]; rw [smoothClamp2DR_eq_self hρstr_pos hv]
  have hgt₂_eq : ∀ v : Euc 2, ‖v‖ ≤ ρ_str → gt₂ v = g₂_loc v := fun v hv => by
    dsimp only [gt₂]; rw [smoothClamp2DR_eq_self hρstr_pos hv]
  have hgt₀_zero : gt₀ 0 = 0 := by rw [hgt₀_eq 0 (by simp [hρstr_pos.le])]; exact hg0_zero
  have hgt₂_zero : gt₂ 0 = 0 := by rw [hgt₂_eq 0 (by simp [hρstr_pos.le])]; exact hg2_zero
  have hderiv_small : ∀ (t : ℝ) (v : Euc 2), |deriv fig15_9CutZ2 t * gt₂ v| ≤ 1 / 2 := fun t v => by
    rw [abs_mul, fig15_9CutZ2_deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : |deriv Real.smoothTransition (4 * t - 2)| ≤ M_tr := hMtr_bd _
    have h2 : |gt₂ v| ≤ 1 / (8 * M_tr) := (hgt_bd v).2.le.trans (min_le_right _ _)
    calc 4 * |deriv Real.smoothTransition (4 * t - 2)| * |gt₂ v|
        ≤ 4 * M_tr * (1 / (8 * M_tr)) := by gcongr
      _ = 1 / 2 := by field_simp [hMtr_pos.ne']; ring
  let H_str : Euc4 → Euc4 := fig15_9Straighten4D gt₀ gt₂
  obtain ⟨hHstr_inj, hHstr_bij⟩ := fig15_9Straighten4D_injective_and_bijective_fderiv hgt₀_cd hgt₂_cd hderiv_small
  let s_len : ℝ := min (ρ_good / 8) (1 / 8)
  have hslen_pos : 0 < s_len := lt_min (by positivity) (by norm_num)
  have huinv_half : ∃ r_h > 0, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_h, u_inv v ∈ Metric.ball b_r (r_u / 2) := by
    have hc : ContinuousAt u_inv 0 := huinv_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv_pos))
    obtain ⟨rh, hrh_pos, hrh_sub⟩ := Metric.mem_nhds_iff.mp
      (hc.preimage_mem_nhds (by rw [huinv_0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hru_pos))))
    exact ⟨rh / 2, half_pos hrh_pos, fun v hv => hrh_sub (Metric.closedBall_subset_ball (half_lt_self hrh_pos) hv)⟩
  obtain ⟨r_h, hrh_pos, hrh_maps⟩ := huinv_half
  let σ : ℝ := min (min (min (ρ_str / 40) (W.r_top / 640)) ((1 - |a_r 0 + c|) / 80))
    (min (min (ρ_good / 640) (s_len / 40)) (r_h / 40))
  have hσ_pos : 0 < σ := lt_min (lt_min (lt_min (by positivity) (by linarith [W.hrtop_pos])) (by linarith [hsc_lt1]))
    (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  have h40σ_str : 40 * σ ≤ ρ_str := by
    have h1 : σ ≤ ρ_str / 40 := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    linarith
  have h40σ_rtop : 40 * σ ≤ W.r_top / 16 := by
    have h1 : σ ≤ W.r_top / 640 := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    linarith
  have h40σ_s : 40 * σ ≤ (1 - |a_r 0 + c|) / 2 := by
    have h1 : σ ≤ (1 - |a_r 0 + c|) / 80 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h40σ_good : 40 * σ < ρ_good / 8 := by
    have h1 : σ ≤ ρ_good / 640 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith [hρgood_pos]
  have h40σ_rh : 40 * σ ≤ r_h := by
    have h1 : σ ≤ r_h / 40 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let M_scale : Euc4 → Euc4 := fig15_9Scale4D σ s_len
  let E_model : Euc4 → Euc4 := H_str ∘ M_scale
  let E_q : Euc4 → M := E_raw ∘ E_model
  obtain ⟨hMsc_inj, hMsc_bij⟩ := fig15_9Scale4D_injective_and_bijective_fderiv hσ_pos hslen_pos
  have hEmodel_cd : ContDiff ℝ ∞ E_model :=
    (fig15_9Straighten4D_contDiff hgt₀_cd hgt₂_cd).comp (fig15_9Scale4D_contDiff hslen_pos)
  have hEmodel_inj : Function.Injective E_model := hHstr_inj.comp hMsc_inj
  have hEmodel_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ E_model z) := fun z => by
    have hcomp := (((fig15_9Straighten4D_contDiff hgt₀_cd hgt₂_cd).differentiable (by simp) (M_scale z)).hasFDerivAt.comp z
      ((fig15_9Scale4D_contDiff (σ := σ) hslen_pos).differentiable (by simp) z).hasFDerivAt).fderiv
    dsimp only [E_model, H_str, M_scale]; rw [hcomp]; exact (hHstr_bij _).comp (hMsc_bij z)
  have hEmodel_maps : ∀ z ∈ Metric.closedBall (0 : Euc4) 40, E_model z ∈ Metric.thickening ρ_good K_seg := fun z hz => by
    have hzn : ‖z‖ ≤ 40 := mem_closedBall_zero_iff.mp hz
    have hcoord : ∀ k : Fin 4, |z k| ≤ 40 := fun k => by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le z k).trans hzn
    let t_str := fig15_9Stretch s_len (z 2)
    have ht_bds := fig15_9Stretch_bounds hslen_pos (z 2)
    let τ_cl : ℝ := max 0 (min 1 t_str)
    have hτ_Icc : τ_cl ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have ht_diff : |t_str - τ_cl| ≤ s_len / 2 := by
      by_cases h0 : t_str ≤ 0
      · have : τ_cl = 0 := by dsimp [τ_cl]; rw [min_eq_right (by linarith), max_eq_left h0]
        rw [this, sub_zero, abs_of_nonpos h0]; linarith [ht_bds.1]
      · by_cases h1 : 1 ≤ t_str
        · have : τ_cl = 1 := by dsimp [τ_cl]; rw [min_eq_left h1, max_eq_right zero_le_one]
          rw [this, abs_of_nonneg (by linarith)]; linarith [ht_bds.2]
        · push Not at h0 h1
          have : τ_cl = t_str := by dsimp [τ_cl]; rw [min_eq_right h1.le, max_eq_right h0.le]
          rw [this, sub_self, abs_zero]; linarith [hslen_pos]
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), 0, τ_cl, 0], ⟨τ_cl, hτ_Icc, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    let v13 : Euc 2 := WithLp.toLp 2 ![σ * z 1, σ * z 3]
    have hcut_bds : |fig15_9CutZ2 t_str| ≤ 1 := by
      dsimp only [fig15_9CutZ2]
      exact abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (4 * t_str - 2)], Real.smoothTransition.le_one _⟩
    have hc0 : |(E_model z) 0| < ρ_good / 4 := by
      change |σ * z 0 + fig15_9CutZ2 t_str * gt₀ v13| < ρ_good / 4
      calc |σ * z 0 + fig15_9CutZ2 t_str * gt₀ v13|
          ≤ |σ * z 0| + |fig15_9CutZ2 t_str * gt₀ v13| := abs_add_le _ _
        _ = σ * |z 0| + |fig15_9CutZ2 t_str| * |gt₀ v13| := by rw [abs_mul, abs_of_pos hσ_pos, abs_mul]
        _ ≤ σ * 40 + 1 * |gt₀ v13| := by gcongr; exact hcoord 0
        _ < ρ_good / 8 + ρ_good / 8 := by linarith [(hgt_bd v13).1, h40σ_good]
        _ = ρ_good / 4 := by ring
    have hc1 : |(E_model z) 1| < ρ_good / 4 := by
      change |σ * z 1| < ρ_good / 4
      rw [abs_mul, abs_of_pos hσ_pos]
      calc σ * |z 1| ≤ σ * 40 := by gcongr; exact hcoord 1
        _ < ρ_good / 8 := by linarith [h40σ_good]
        _ < ρ_good / 4 := by linarith [hρgood_pos]
    have hc2 : |(E_model z) 2 - τ_cl| < ρ_good / 4 := by
      change |t_str + fig15_9CutZ2 t_str * gt₂ v13 - τ_cl| < ρ_good / 4
      have hre : t_str + fig15_9CutZ2 t_str * gt₂ v13 - τ_cl = (t_str - τ_cl) + fig15_9CutZ2 t_str * gt₂ v13 := by ring
      rw [hre]
      calc |(t_str - τ_cl) + fig15_9CutZ2 t_str * gt₂ v13|
          ≤ |t_str - τ_cl| + |fig15_9CutZ2 t_str| * |gt₂ v13| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ s_len / 2 + 1 * |gt₂ v13| := by gcongr
        _ < ρ_good / 16 + ρ_good / 8 := by
            have hs1 : s_len ≤ ρ_good / 8 := min_le_left _ _
            have hg2 : |gt₂ v13| < ρ_good / 8 := lt_of_lt_of_le (hgt_bd v13).2 (min_le_left _ _)
            linarith
        _ < ρ_good / 4 := by linarith [hρgood_pos]
    have hc3 : |(E_model z) 3| < ρ_good / 4 := by
      change |σ * z 3| < ρ_good / 4
      rw [abs_mul, abs_of_pos hσ_pos]
      calc σ * |z 3| ≤ σ * 40 := by gcongr; exact hcoord 3
        _ < ρ_good / 8 := by linarith [h40σ_good]
        _ < ρ_good / 4 := by linarith [hρgood_pos]
    have hsq : ‖E_model z - WithLp.toLp 2 ![(0 : ℝ), 0, τ_cl, 0]‖ ^ 2 =
        (E_model z) 0 ^ 2 + (E_model z) 1 ^ 2 + ((E_model z) 2 - τ_cl) ^ 2 + (E_model z) 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h0sq : (E_model z) 0 ^ 2 < (ρ_good / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg ((E_model z) 0), hc0]
    have h1sq : (E_model z) 1 ^ 2 < (ρ_good / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg ((E_model z) 1), hc1]
    have h2sq : ((E_model z) 2 - τ_cl) ^ 2 < (ρ_good / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg ((E_model z) 2 - τ_cl), hc2]
    have h3sq : (E_model z) 3 ^ 2 < (ρ_good / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg ((E_model z) 3), hc3]
    nlinarith only [norm_nonneg (E_model z - WithLp.toLp 2 ![(0 : ℝ), 0, τ_cl, 0]), hρgood_pos, hsq, h0sq, h1sq, h2sq, h3sq]
  have hEq_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_q (Metric.ball (0 : Euc4) 40) :=
    (hEraw_sm.mono hρinj'_sub).comp hEmodel_cd.contMDiff.contMDiffOn fun z hz =>
      Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z (Metric.ball_subset_closedBall hz))
  have hEq_inj : Set.InjOn E_q (Metric.ball (0 : Euc4) 40) := fun z₁ hz₁ z₂ hz₂ hEq12 =>
    hEmodel_inj (hρinj'_inj (Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z₁ (Metric.ball_subset_closedBall hz₁)))
      (Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z₂ (Metric.ball_subset_closedBall hz₂))) hEq12)
  have hEq_bij : ∀ z ∈ Metric.ball (0 : Euc4) 40, Function.Bijective (fderiv ℝ (chartAt Euc4 (E_q z) ∘ E_q) z) := fun z hz => by
    have hz_raw : E_model z ∈ U_raw := hρinj'_sub (Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z (Metric.ball_subset_closedBall hz)))
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (E_raw (E_model z)) ∘ E_raw) (E_model z) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (E_raw (E_model z))) (E_raw (E_model z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (hEraw_sm.contMDiffAt (hUraw_open.mem_nhds hz_raw)))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ E_model z := hEmodel_cd.differentiable (by simp) z
    have hcomp : fderiv ℝ (chartAt Euc4 (E_q z) ∘ E_q) z =
        (fderiv ℝ (chartAt Euc4 (E_raw (E_model z)) ∘ E_raw) (E_model z)).comp (fderiv ℝ E_model z) :=
      (hd1.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv
    rw [hcomp]; exact (hEraw_bij (E_model z) hz_raw).comp (hEmodel_bij z)
  obtain ⟨Φ15, hΦ15_eq, hΦ15_cd, hΦ15_symm_cd, hΦ15_supp, hΦ15_sheet, hΦ15_disj, hΦ15_inter⟩ := fig15_9_diffeo_4d
  obtain ⟨Ψ_q, hΨq_sm, hΨq_symm_sm, hΨq_on, hΨq_out⟩ := lift_diffeo_along_embedding_4d
    Metric.isOpen_ball (by norm_num : (0 : ℝ) < 36) (by norm_num : (36 : ℝ) < 38)
    (Metric.closedBall_subset_ball (by norm_num)) hEq_sm hEq_inj hEq_bij Φ15 hΦ15_cd hΦ15_symm_cd
    (fun z hz => (hΦ15_supp z hz).1)
  let K_supp : Set M := E_q '' Metric.closedBall (0 : Euc4) 36
  have hKsupp_cpt : IsCompact K_supp :=
    (isCompact_closedBall (0 : Euc4) 36).image_of_continuousOn
      (hEq_sm.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
  have hKsupp_sub_good : K_supp ⊆ U_goodM := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hρgood_sub_good (hEmodel_maps z (Metric.closedBall_subset_closedBall (by norm_num) hz))).2
  have hKsupp_U : K_supp ⊆ U_nbhd := hKsupp_sub_good.trans (fun _ h => h.1.1.1)
  have hKsupp_disj_avoid : Disjoint K_supp K_avoid :=
    Set.disjoint_left.mpr fun _ hy hK => (hKsupp_sub_good hy).1.1.2 hK
  have hKsupp_sub_W : K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨T_arc4 (E_model z), (hρgood_sub_good (hEmodel_maps z (Metric.closedBall_subset_closedBall (by norm_num) hz))).1, rfl⟩
  have hKsupp_maps : ∀ y ∈ K_supp, Ψ_q y ∈ K_supp := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)]
    refine ⟨Φ15 z, ?_, rfl⟩
    by_contra hnot
    have := (hΦ15_supp (Φ15 z) hnot).2; rw [Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
  -- Step 6: Characterize `f_S u ∈ K_supp` for `u ∈ closedBall b_r r_u` (same 40 lines as `exists_fig15_9_diffeo_on_whitney_4d`)!
  have hfS_on_Ksupp : ∀ u ∈ Metric.closedBall b_r r_u, ∀ z ∈ Metric.closedBall (0 : Euc4) 36,
      f_S u = E_q z → z 0 = 0 ∧ z 2 = 1 ∧ u = u_inv (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
    intro u hu z hz hfeq
    have hz40 : z ∈ Metric.closedBall (0 : Euc4) 40 := Metric.closedBall_subset_closedBall (by norm_num) hz
    have hEm_th : E_model z ∈ Metric.thickening ρ_inj' K_seg :=
      Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z hz40)
    have hSloc_eq : S_loc u = E_model z := by
      change e_a (f_S u) = E_model z; rw [hfeq]; exact hea_apply (E_model z) hEm_th
    have hv13_norm : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ≤ 40 * σ := by
      have hzn : ‖z‖ ≤ 40 := mem_closedBall_zero_iff.mp hz40
      have hsq : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have h1 : (σ * z 1) ^ 2 + (σ * z 3) ^ 2 = σ ^ 2 * (z 1 ^ 2 + z 3 ^ 2) := by ring
        rw [h1]; nlinarith only [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg σ]
      have hz2 : ‖z‖ ^ 2 ≤ 40 ^ 2 := by nlinarith only [norm_nonneg z, hzn]
      have hsq2 : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ (40 * σ) ^ 2 :=
        calc ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := hsq
          _ ≤ σ ^ 2 * 40 ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg σ)
          _ = (40 * σ) ^ 2 := by ring
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * z 1, σ * z 3]), hσ_pos, hsq2]
    have hv13_ball : WithLp.toLp 2 ![σ * z 1, σ * z 3] ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ρ_str ≤ r_v1 / 4 := min_le_left _ _
      linarith only [hv13_norm, h40σ_str, h1, hrv1_le, hrv1_pos]
    have hπu_eq : π₁₃ u = WithLp.toLp 2 ![σ * z 1, σ * z 3] := by
      ext i; fin_cases i <;> simp [π₁₃, hSloc_eq, E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D]
    have hu_eq : u = u_inv (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
      rw [← hπu_eq]; exact (huinv_left u (Metric.closedBall_subset_closedBall hru_le1 hu) (by rw [hπu_eq]; exact hv13_ball)).symm
    have h2_eq : 1 + gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3]) =
        fig15_9Stretch s_len (z 2) + fig15_9CutZ2 (fig15_9Stretch s_len (z 2)) * gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
      have h := congrArg (fun w : Euc4 => w 2) hSloc_eq
      have hL : S_loc u 2 = 1 + gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
        rw [hu_eq, hgt₂_eq _ (hv13_norm.trans h40σ_str)]; change _ = 1 + (S_loc _ 2 - 1); ring
      simpa [hL, E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D] using h
    have hstr_one : fig15_9Stretch s_len (z 2) = 1 := by
      have hmono : StrictMono (fun t : ℝ => t + fig15_9CutZ2 t * gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3])) := by
        refine strictMono_of_deriv_pos fun t => ?_
        have hd : HasDerivAt (fun τ : ℝ => τ + fig15_9CutZ2 τ * gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3]))
            (1 + deriv fig15_9CutZ2 t * gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3])) t :=
          (hasDerivAt_id t).fun_add (((fig15_9CutZ2_contDiff.differentiable (by simp) t).hasDerivAt).mul_const _)
        rw [hd.deriv]; linarith only [(abs_le.mp (hderiv_small t (WithLp.toLp 2 ![σ * z 1, σ * z 3]))).1]
      apply hmono.injective; dsimp only
      rw [fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]; exact h2_eq.symm
    have hz2_eq : z 2 = 1 := (fig15_9Stretch_strictMono hslen_pos).injective (hstr_one.trans (fig15_9Stretch_one hslen_pos).symm)
    have hz0_eq : z 0 = 0 := by
      have h := congrArg (fun w : Euc4 => w 0) hSloc_eq
      have hL : S_loc u 0 = gt₀ (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
        rw [hu_eq, hgt₀_eq _ (hv13_norm.trans h40σ_str)]
      simp only [hL, E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, hz2_eq, fig15_9Stretch_one hslen_pos, fig15_9CutZ2_one (t := 1) (by norm_num), one_mul] at h
      have : σ * z 0 = 0 := by linarith only [h]
      exact (mul_eq_zero.mp this).resolve_left hσ_pos.ne'
    exact ⟨hz0_eq, hz2_eq, hu_eq⟩
  have hKsupp_in_half : ∀ u ∈ Metric.closedBall b_r r_u, W.wCore u ∈ K_supp → u ∈ Metric.ball b_r (r_u / 2) := by
    rintro u hu ⟨z, hz, hfeq⟩
    have hfeq' : f_S u = E_q z := (hfS_eq_on u (Metric.closedBall_subset_closedBall hru_le_b02 hu)).trans hfeq.symm
    obtain ⟨_, _, rfl⟩ := hfS_on_Ksupp u hu z hz hfeq'
    refine hrh_maps _ (mem_closedBall_zero_iff.mpr ?_)
    have hzn : ‖z‖ ≤ 36 := mem_closedBall_zero_iff.mp hz
    have hsq : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have h1 : (σ * z 1) ^ 2 + (σ * z 3) ^ 2 = σ ^ 2 * (z 1 ^ 2 + z 3 ^ 2) := by ring
      rw [h1]; nlinarith only [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg σ]
    have hsq2 : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
      have hz2 : ‖z‖ ^ 2 ≤ 40 ^ 2 := by nlinarith only [norm_nonneg z, hzn]
      calc ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := hsq
        _ ≤ σ ^ 2 * 40 ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg σ)
        _ = (40 * σ) ^ 2 := by ring
    exact (by nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * z 1, σ * z 3]), hσ_pos, hsq2] : _ ≤ 40 * σ).trans h40σ_rh
  -- Disjointness of `Ψ_q (W.wCore u)` (`u ∈ ball b_r r_u`) from `W.wCore '' (parabLens2D \ ball b_r r_u)`:
  have hdisj_W_off : ∀ u ∈ Metric.ball b_r r_u, ∀ p ∈ parabLens2D,
      p ∉ Metric.ball b_r r_u → Ψ_q (W.wCore u) ≠ W.wCore p := by
    intro u hu_b p hpL hpNB hWeq
    have hu : u ∈ Metric.closedBall b_r r_u := Metric.ball_subset_closedBall hu_b
    have hfu_eq : f_S u = W.wCore u := hfS_eq_on u (Metric.closedBall_subset_closedBall hru_le_b02 hu)
    by_cases hfuK : W.wCore u ∈ K_supp
    · rcases hfuK with ⟨z, hz, hfeq⟩
      obtain ⟨hz0, hz2, _⟩ := hfS_on_Ksupp u hu z hz (hfu_eq.trans hfeq.symm)
      have hΨ_val : Ψ_q (W.wCore u) = E_q (Φ15 z) := by
        rw [← hfeq]; exact hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)
      have hΦz_36 : Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 := by
        by_contra hnot
        have := (hΦ15_supp (Φ15 z) hnot).2; rw [Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
      have hWp_in_K : W.wCore p ∈ K_supp := by rw [← hWeq, hΨ_val]; exact ⟨Φ15 z, hΦz_36, rfl⟩
      by_cases hp_inB : p ∈ Metric.ball b_r (r_u1 / 2)
      · have hp_le_b02 : p ∈ Metric.closedBall b_r (r_b0 / 2) :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball ((half_le_self hru1_pos.le).trans hru1_le) hp_inB)
        have hfp : f_S p = E_q (Φ15 z) := (hfS_eq_on p hp_le_b02).trans (hWeq.symm.trans hΨ_val)
        have hEm_th : E_model (Φ15 z) ∈ Metric.thickening ρ_inj' K_seg :=
          Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps (Φ15 z) (Metric.closedBall_subset_closedBall (by norm_num) hΦz_36))
        have hSloc_p : S_loc p = E_model (Φ15 z) := by
          change e_a (f_S p) = E_model (Φ15 z); rw [hfp]; exact hea_apply _ hEm_th
        have hv13_norm : ‖WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]‖ ≤ 40 * σ := by
          have hzn : ‖Φ15 z‖ ≤ 36 := mem_closedBall_zero_iff.mp hΦz_36
          have hsq : ‖WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]‖ ^ 2 ≤ σ ^ 2 * ‖Φ15 z‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            have h1 : (σ * (Φ15 z) 1) ^ 2 + (σ * (Φ15 z) 3) ^ 2 = σ ^ 2 * ((Φ15 z) 1 ^ 2 + (Φ15 z) 3 ^ 2) := by ring
            rw [h1]; nlinarith only [sq_nonneg ((Φ15 z) 0), sq_nonneg ((Φ15 z) 2), sq_nonneg σ]
          have hsq2 : ‖WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
            have hz2 : ‖Φ15 z‖ ^ 2 ≤ 40 ^ 2 := by nlinarith only [norm_nonneg (Φ15 z), hzn]
            calc _ ≤ σ ^ 2 * ‖Φ15 z‖ ^ 2 := hsq
              _ ≤ σ ^ 2 * 40 ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg σ)
              _ = (40 * σ) ^ 2 := by ring
          nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]), hσ_pos, hsq2]
        have hv13_ball : WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3] ∈ Metric.ball (0 : Euc 2) r_v := by
          rw [Metric.mem_ball, dist_zero_right]
          have h1 : ρ_str ≤ r_v1 / 4 := min_le_left _ _
          linarith only [hv13_norm, h40σ_str, h1, hrv1_le, hrv1_pos]
        have hπp : π₁₃ p = WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3] := by
          ext i; fin_cases i <;> simp [π₁₃, hSloc_p, E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D]
        have hp_eq_inv : p = u_inv (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]) := by
          rw [← hπp]
          exact (huinv_left p (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hru1_pos.le) hp_inB))
            (by rw [hπp]; exact hv13_ball)).symm
        have hp_half : p ∈ Metric.ball b_r (r_u / 2) := hp_eq_inv ▸ hrh_maps _ (mem_closedBall_zero_iff.mpr (hv13_norm.trans h40σ_rh))
        exact hpNB (Metric.ball_subset_ball (half_le_self hru_pos.le) hp_half)
      · have hp_not_far : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ T_arc4 '' Metric.thickening ρ_inj' K_seg := by
          by_contra hnot
          exact (hKsupp_sub_good hWp_in_K).1.2 ⟨p, ⟨⟨hpL, hnot⟩, hp_inB⟩, rfl⟩
        rcases hp_not_far with ⟨w, hw_th, hw_eq⟩
        have hw_Eraw : W.wCore p = E_raw w := by
          change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = W.Ψ_W (T_arc4 w); rw [hw_eq]
        have hEm_eq_w : E_model (Φ15 z) = w :=
          hρinj'_inj (Metric.thickening_mono hρgood_le_inj K_seg
            (hEmodel_maps (Φ15 z) (Metric.closedBall_subset_closedBall (by norm_num) hΦz_36))) hw_th
            (hΨ_val.symm.trans (hWeq.trans hw_Eraw))
        have hw1 : w 1 = 0 := by have := congrArg (fun x : Euc4 => x 3) hw_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
        have hw3 : w 3 = 0 := by have := congrArg (fun x : Euc4 => x 0) hw_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
        have hΦ1 : (Φ15 z) 1 = 0 := by
          have h := congrArg (fun x : Euc4 => x 1) hEm_eq_w
          simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
            WithLp.ofLp_toLp, Matrix.cons_val_one, hw1] at h
          exact (mul_eq_zero.mp h).resolve_left hσ_pos.ne'
        have hΦ3 : (Φ15 z) 3 = 0 := by
          have h := congrArg (fun x : Euc4 => x 3) hEm_eq_w
          simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
            WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hw3] at h
          exact (mul_eq_zero.mp h).resolve_left hσ_pos.ne'
        have hw2_nonneg : 0 ≤ w 2 := by
          have hinv := congrArg T_arc4Inv hw_eq
          dsimp only [T_arc4Inv, T_arc4] at hinv
          rw [fig15_9ArcMap4D_left_inv hL_pos c] at hinv
          have h2 := congrArg (fun x : Euc4 => x 2) hinv
          simp only [fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, WithLp.ofLp_toLp,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
          rw [h2]; exact div_nonneg (by linarith only [hpL.2.1]) hL_pos.le
        have hΦ2_nonneg : 0 ≤ (Φ15 z) 2 := by
          have h2 := congrArg (fun x : Euc4 => x 2) hEm_eq_w
          have hg2_0 : gt₂ (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]) = 0 := by
            have hz0 : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
            rw [hΦ1, hΦ3, mul_zero, hz0]; exact hgt₂_zero
          simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
            WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.tail_cons, Matrix.head_cons] at h2
          rw [hg2_0, mul_zero, add_zero] at h2
          rw [← h2] at hw2_nonneg
          exact (fig15_9Stretch_nonneg_iff hslen_pos _).mp hw2_nonneg
        exact Set.disjoint_left.mp hΦ15_disj ⟨z, ⟨hz0, hz2⟩, rfl⟩ ⟨hΦ1, hΦ2_nonneg, hΦ3⟩
    · rw [(hΨq_out (W.wCore u) hfuK).1] at hWeq
      by_cases hp_inB : p ∈ Metric.ball b_r (r_u1 / 2)
      · have hp_eq_u : u = p := hrb0_sub.2.2.1 u (Metric.closedBall_subset_closedBall hru_lt_b0.le hu)
          p (Metric.ball_subset_closedBall (Metric.ball_subset_ball ((half_le_self hru1_pos.le).trans (hru1_le.trans (half_le_self hrb0_pos.le))) hp_inB)) hWeq
        exact hpNB (hp_eq_u ▸ hu_b)
      · have hu_eq : u = b_r := hfu_hits_W_only_br u hu p hpL hp_inB (hfu_eq.trans hWeq)
        subst hu_eq
        apply hfuK
        refine ⟨z_top, by rw [mem_closedBall_zero_iff]; norm_num [z_top, EuclideanSpace.norm_eq, Fin.sum_univ_four], ?_⟩
        rw [← hab_eq, ← hEraw_ztop]
        change E_raw (E_model z_top) = E_raw z_top
        congr 1; ext k; fin_cases k <;>
          simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, z_top,
            fig15_9Stretch_one hslen_pos, fig15_9CutZ2_one (t := 1) (by norm_num),
            show (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 by ext i; fin_cases i <;> rfl, hgt₀_zero, hgt₂_zero]
  -- Step 7: Characterize the 2 explicit transverse hits `(u_pos, q_pos)` and `(u_neg, q_neg)` on `parabSheetF`!
  let u_pos : Euc 2 := u_inv (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)])
  let u_neg : Euc 2 := u_inv (WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)])
  let q_pos : Euc 2 := WithLp.toLp 2 ![a_r 0 + c, σ * fingerRoot]
  let q_neg : Euc 2 := WithLp.toLp 2 ![a_r 0 + c, -(σ * fingerRoot)]
  have hfr_lt1 : fingerRoot < 1 := by have hsq := fingerRoot_sq; nlinarith [fingerRoot_pos]
  have hfS_u_sgn : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      let z_s : Euc4 := WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 1, 0]
      let u_s : Euc 2 := u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])
      let q_s : Euc 2 := WithLp.toLp 2 ![a_r 0 + c, σ * (sgn * fingerRoot)]
      u_s ∈ Metric.ball b_r (r_u / 2) ∧
      z_s ∈ Metric.closedBall (0 : Euc4) 36 ∧
      f_S u_s = E_q z_s ∧
      Ψ_q (f_S u_s) = Φ_col (parabSheetF q_s) ∧
      Ψ_q (f_S u_s) ∈ K_supp := by
    intro sgn hsgn z_s u_s q_s
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hvs_norm : ‖WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)]‖ ≤ 40 * σ := by
      have hsq : ‖WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [mul_pow, mul_pow, hs2, one_mul, mul_pow]
      have hsq2 : ‖WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]; exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) (by nlinarith only [hσ_pos, hfr_lt1])
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)]), hσ_pos, hsq2]
    have hus_ball : u_s ∈ Metric.ball b_r (r_u / 2) :=
      hrh_maps _ (mem_closedBall_zero_iff.mpr (hvs_norm.trans h40σ_rh))
    have hzs_36 : z_s ∈ Metric.closedBall (0 : Euc4) 36 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z_s‖ ^ 2 = 3 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [z_s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
      nlinarith only [norm_nonneg z_s, hsq]
    have hvs_rv : WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ρ_str ≤ r_v1 / 4 := min_le_left _ _
      linarith only [hvs_norm, h40σ_str, h1, hrv1_le, hrv1_pos]
    have hEm_zs : E_model z_s = S_loc u_s := by
      have hgt0_s := hgt₀_eq _ (hvs_norm.trans h40σ_str)
      have hgt2_s := hgt₂_eq _ (hvs_norm.trans h40σ_str)
      have hright := huinv_right _ hvs_rv
      have h1_eq : S_loc u_s 1 = σ * (sgn * fingerRoot) := congrArg (fun w : Euc 2 => w 0) hright
      have h3_eq : S_loc u_s 3 = 0 := congrArg (fun w : Euc 2 => w 1) hright
      ext k; fin_cases k
      · change (E_model z_s) 0 = S_loc u_s 0
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, fig15_9Stretch_one hslen_pos,
          fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]
        rw [hgt0_s]
      · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, z_s, h1_eq]
      · change (E_model z_s) 2 = S_loc u_s 2
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, fig15_9Stretch_one hslen_pos,
          fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]
        rw [hgt2_s]; change 1 + (S_loc u_s 2 - 1) = S_loc u_s 2; ring
      · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, z_s, h3_eq]
    have hfS_eq : f_S u_s = E_q z_s := by
      have hus_cl : u_s ∈ Metric.closedBall b_r r_u :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hru_pos]) hus_ball)
      calc f_S u_s = e_a.symm (S_loc u_s) := (e_a.left_inv (hfu_cl_good u_s hus_cl).1).symm
        _ = e_a.symm (E_model z_s) := by rw [hEm_zs]
        _ = E_raw (E_model z_s) := hea_symm _ (Metric.thickening_mono hρgood_le_inj K_seg
            (hEmodel_maps z_s (Metric.closedBall_subset_closedBall (by norm_num) hzs_36)))
    have hΦzs : Φ15 z_s = WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0] := by
      rw [hΦ15_sheet (sgn * fingerRoot) 0]
      ext k; fin_cases k
      · rfl
      · rfl
      · have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have harg : 1 - ((sgn * fingerRoot) ^ 2 + (0 : ℝ) ^ 2) = 1 / 2 := by
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        simp only [harg, smoothTransition_half]; norm_num
      · rfl
    have hΦzs_36 : Φ15 z_s ∈ Metric.closedBall (0 : Euc4) 36 := by
      rw [hΦzs, mem_closedBall_zero_iff]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]‖ ^ 2 = 1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]), hsq]
    have hEq_Φzs : E_q (Φ15 z_s) = Φ_col (parabSheetF q_s) := by
      rw [hΦzs]
      have hT_eq : T_arc4 (E_model (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0])) = parabSheetF q_s := by
        ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          fig15_9Stretch_zero hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), T_arc4, fig15_9ArcMap4D,
          parabGuidingArcDiffeo, parabSheetF, q_s]
      change W.Ψ_W (T_arc4 (E_model (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]))) = Φ_col (parabSheetF q_s)
      rw [hT_eq]
      have hqs0 : |q_s 0| ≤ 1 + W.r_top / 8 := by change |a_r 0 + c| ≤ 1 + W.r_top / 8; linarith only [hsc_lt1, W.hrtop_pos]
      have hqs1 : |q_s 1| ≤ W.r_top / 8 := by
        change |σ * (sgn * fingerRoot)| ≤ W.r_top / 8
        rw [abs_mul, abs_mul, abs_of_pos hσ_pos, hsgn_abs, one_mul, abs_of_pos fingerRoot_pos]
        nlinarith only [h40σ_rtop, hfr_lt1, hσ_pos, W.hrtop_pos]
      exact (hF_eq_Ψ q_s hqs0 hqs1).symm
    have hΨ_eq : Ψ_q (f_S u_s) = E_q (Φ15 z_s) := by
      rw [hfS_eq]; exact hΨq_on z_s (Metric.closedBall_subset_closedBall (by norm_num) hzs_36)
    exact ⟨hus_ball, hzs_36, hfS_eq, hΨ_eq.trans hEq_Φzs, hΨ_eq ▸ ⟨Φ15 z_s, hΦzs_36, rfl⟩⟩
  have hpos_d := hfS_u_sgn 1 (Or.inl rfl)
  have hneg_d := hfS_u_sgn (-1) (Or.inr rfl)
  have hu_pos_eq : u_inv (WithLp.toLp 2 ![σ * (1 * fingerRoot), (0 : ℝ)]) = u_pos := by simp [u_pos]
  have hu_neg_eq : u_inv (WithLp.toLp 2 ![σ * (-1 * fingerRoot), (0 : ℝ)]) = u_neg := by simp [u_neg]
  have hq_pos_eq : WithLp.toLp 2 ![a_r 0 + c, σ * (1 * fingerRoot)] = q_pos := by simp [q_pos]
  have hq_neg_eq : WithLp.toLp 2 ![a_r 0 + c, σ * (-1 * fingerRoot)] = q_neg := by simp [q_neg]
  rw [hu_pos_eq, hq_pos_eq] at hpos_d
  rw [hu_neg_eq, hq_neg_eq] at hneg_d
  have hupos_ne : u_pos ≠ u_neg := by
    intro hEq_u
    have h1 := congrArg π₁₃ hEq_u
    have hv_p : WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsq2 : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]; exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) (by nlinarith only [hσ_pos, hfr_lt1])
      have hn : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ≤ 40 * σ := by
        nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]), hσ_pos, hsq2]
      have h1' : ρ_str ≤ r_v1 / 4 := min_le_left _ _
      linarith only [hn, h40σ_str, h1', hrv1_le, hrv1_pos]
    have hv_n : WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs, neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsq2 : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]; exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) (by nlinarith only [hσ_pos, hfr_lt1])
      have hn : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ≤ 40 * σ := by
        nlinarith only [norm_nonneg (WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]), hσ_pos, hsq2]
      have h1' : ρ_str ≤ r_v1 / 4 := min_le_left _ _
      linarith only [hn, h40σ_str, h1', hrv1_le, hrv1_pos]
    have h1' : π₁₃ (u_inv (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)])) =
        π₁₃ (u_inv (WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)])) := h1
    rw [huinv_right _ hv_p, huinv_right _ hv_n] at h1'
    have h0 := congrArg (fun w : Euc 2 => w 0) h1'
    change σ * fingerRoot = -(σ * fingerRoot) at h0
    linarith only [h0, mul_pos hσ_pos fingerRoot_pos]
  have hqpos_ne : q_pos ≠ q_neg := fun h => by
    have h1 := congrArg (fun w : Euc 2 => w 1) h
    change σ * fingerRoot = -(σ * fingerRoot) at h1
    linarith only [h1, mul_pos hσ_pos fingerRoot_pos]
  -- Transversality of `Ψ_q ∘ f_S` against `Φ_col ∘ parabSheetF` at `(u_pos, q_pos)` and `(u_neg, q_neg)`:
  obtain ⟨e_Eq, heEq_max, heEq_src, heEq_tgt, heEq_symm, heEq_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball hEq_sm hEq_inj hEq_bij
  have htr_sgn : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      let u_s : Euc 2 := u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])
      let q_s : Euc 2 := WithLp.toLp 2 ![a_r 0 + c, σ * (sgn * fingerRoot)]
      IsManifoldTransverseAt 4 (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_s q_s := by
    intro sgn hsgn u_s q_s
    have hsd := hfS_u_sgn sgn hsgn
    have hu_in_src : Ψ_q (f_S u_s) ∈ e_Eq.source := by
      rw [heEq_src]; exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num)) hsd.2.2.2.2
    have hF_sm_qs : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Φ_col ∘ parabSheetF) q_s := by
      have hqs0 : |q_s 0| < 1 + W.r_top / 8 := by change |a_r 0 + c| < 1 + W.r_top / 8; linarith only [hsc_lt1, W.hrtop_pos]
      have hqs1 : |q_s 1| < W.r_top / 8 := by
        have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        change |σ * (sgn * fingerRoot)| < W.r_top / 8
        rw [abs_mul, abs_mul, abs_of_pos hσ_pos, hs1, one_mul, abs_of_pos fingerRoot_pos]
        nlinarith only [h40σ_rtop, hfr_lt1, hσ_pos, W.hrtop_pos]
      have hopenF : IsOpen {q : Euc 2 | |q 0| < 1 + W.r_top / 8 ∧ |q 1| < W.r_top / 8} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
      have hΨF_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (W.Ψ_W ∘ parabSheetF) q_s :=
        (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
          (hF_in_thW q_s hqs0.le hqs1.le))).comp q_s parabSheetF_contDiff.contMDiff.contMDiffAt
      exact hΨF_at.congr_of_eventuallyEq (Filter.eventually_of_mem (hopenF.mem_nhds ⟨hqs0, hqs1⟩)
        fun q hq => hF_eq_Ψ q hq.1.le hq.2.le)
    have hsign_ne : manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_s q_s ≠ 0 := by
      rw [manifoldTransverseSign4D_eq_of_chart orient (hΨq_sm.comp hfS_sm).contMDiffAt hF_sm_qs hsd.2.2.2.1 heEq_max hu_in_src]
      let pS : Euc 2 := WithLp.toLp 2 ![sgn * fingerRoot, (0 : ℝ)]
      let pF : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot]
      let T_L : Euc 2 → Euc 2 := fun p => u_inv (σ • p)
      let T_R : Euc 2 → Euc 2 := fun q => WithLp.toLp 2 ![a_r 0 + c + σ * q 0, σ * q 1]
      have hTL_pS : T_L pS = u_s := by dsimp only [T_L, u_s, pS]; congr 1; ext i; fin_cases i <;> simp
      have hTR_pF : T_R pF = q_s := by ext i; fin_cases i <;> simp [T_R, pF, q_s]
      have hσpS_ball : σ • pS ∈ Metric.ball (0 : Euc 2) r_v := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
        have hsq : ‖pS‖ ^ 2 = 1 / 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          simp only [pS, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        have hpS_lt : ‖pS‖ < 1 := by nlinarith only [norm_nonneg pS, hsq]
        have h1' : ρ_str ≤ r_v1 / 4 := min_le_left _ _
        nlinarith only [hpS_lt, h40σ_str, h1', hrv1_le, hrv1_pos, hσ_pos]
      have hσpS_eq : σ • pS = WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)] := by ext i; fin_cases i <;> simp [pS]
      have hTL_diff : DifferentiableAt ℝ T_L pS :=
        ((huinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hσpS_ball)).differentiableAt (by simp)).comp pS
          (differentiableAt_id.const_smul σ)
      have hdet_TL : LinearMap.det (fderiv ℝ T_L pS).toLinearMap =
          σ ^ 2 * LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap := by
        have hfd : fderiv ℝ T_L pS = (fderiv ℝ u_inv (σ • pS)).comp (σ • ContinuousLinearMap.id ℝ (Euc 2)) := by
          have h1 := ((huinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hσpS_ball)).differentiableAt (by simp)).hasFDerivAt
          have h2 : HasFDerivAt (fun p : Euc 2 => σ • p) (σ • ContinuousLinearMap.id ℝ (Euc 2)) pS :=
            (hasFDerivAt_id pS).const_smul σ
          exact (h1.comp pS h2).fderiv
        rw [hfd]
        change LinearMap.det ((fderiv ℝ u_inv (σ • pS)).toLinearMap.comp (σ • ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap) = _
        rw [LinearMap.det_comp, hσpS_eq]
        have hdet_smul : LinearMap.det (σ • ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap = σ ^ 2 := by
          change LinearMap.det (σ • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2)) = σ ^ 2
          rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]; ring
        rw [hdet_smul, mul_comm]
      have hdet_TL_ne : LinearMap.det (fderiv ℝ T_L pS).toLinearMap ≠ 0 := by
        rw [hdet_TL]; exact mul_ne_zero (pow_ne_zero 2 hσ_pos.ne') (hdet_ne _ (hσpS_eq ▸ hσpS_ball))
      have hTR_cd : ContDiff ℝ ∞ T_R := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
        fin_cases k
        · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
        · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      have hdet_TR : LinearMap.det (fderiv ℝ T_R pF).toLinearMap = σ ^ 2 := by
        have hfd : fderiv ℝ T_R pF = σ • ContinuousLinearMap.id ℝ (Euc 2) := by
          have hEq_TR : T_R = fun q => WithLp.toLp 2 ![a_r 0 + c, (0 : ℝ)] + σ • q := by
            funext q; ext k; fin_cases k <;> simp [T_R]
          rw [hEq_TR]
          have h1 : HasFDerivAt (fun q : Euc 2 => WithLp.toLp 2 ![a_r 0 + c, (0 : ℝ)] + σ • q)
              (0 + σ • ContinuousLinearMap.id ℝ (Euc 2)) pF :=
            (hasFDerivAt_const (𝕜 := ℝ) (WithLp.toLp 2 ![a_r 0 + c, (0 : ℝ)]) pF).fun_add ((hasFDerivAt_id (𝕜 := ℝ) pF).const_smul σ)
          rw [h1.fderiv, zero_add]
        rw [hfd]; change LinearMap.det (σ • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2)) = σ ^ 2
        rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]; ring
      have hdet_TR_pos : 0 < LinearMap.det (fderiv ℝ T_R pF).toLinearMap := by rw [hdet_TR]; positivity
      have hL_diff : DifferentiableAt ℝ (e_Eq ∘ (Ψ_q ∘ f_S)) (T_L pS) := by
        rw [hTL_pS]
        exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heEq_max).contMDiffAt
          (e_Eq.open_source.mem_nhds hu_in_src)).comp u_s (hΨq_sm.comp hfS_sm).contMDiffAt)).differentiableAt (by simp)
      have hR_diff : DifferentiableAt ℝ (e_Eq ∘ (Φ_col ∘ parabSheetF)) (T_R pF) := by
        rw [hTR_pF]
        have hqs_src : (Φ_col ∘ parabSheetF) q_s ∈ e_Eq.source := by
          change Φ_col (parabSheetF q_s) ∈ e_Eq.source; rw [← hsd.2.2.2.1]; exact hu_in_src
        exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heEq_max).contMDiffAt
          (e_Eq.open_source.mem_nhds hqs_src)).comp q_s hF_sm_qs)).differentiableAt (by simp)
      let sheetS : Euc 2 → Euc4 := fun p =>
        WithLp.toLp 2 ![(0 : ℝ), p 0, 1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2)), p 1]
      let sheetF : Euc 2 → Euc4 := fun q => WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0]
      have hL_ev : ((e_Eq ∘ (Ψ_q ∘ f_S)) ∘ T_L) =ᶠ[𝓝 pS] sheetS := by
        have hpS_lt2 : ‖pS‖ < 2 := by
          have hsq : ‖pS‖ ^ 2 = 1 / 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
            simp only [pS, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
          nlinarith only [norm_nonneg pS, hsq]
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hpS_lt2))] with p hp
        have hpn : ‖p‖ < 2 := by rwa [Metric.mem_ball, dist_zero_right] at hp
        have hσp_le : ‖σ • p‖ ≤ 40 * σ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]; nlinarith only [hσ_pos, hpn]
        have hσp_rv : σ • p ∈ Metric.ball (0 : Euc 2) r_v := by
          rw [Metric.mem_ball, dist_zero_right]
          have h1' : ρ_str ≤ r_v1 / 4 := min_le_left _ _
          linarith only [hσp_le, h40σ_str, h1', hrv1_le, hrv1_pos]
        have hzp_38 : WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1] ∈ Metric.closedBall (0 : Euc4) 38 := by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]‖ ^ 2 = 1 + ‖p‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]; ring
          nlinarith only [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]), norm_nonneg p, hpn, hsq]
        have hEm_p : E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]) = S_loc (T_L p) := by
          have hgt0_p := hgt₀_eq (σ • p) (hσp_le.trans h40σ_str)
          have hgt2_p := hgt₂_eq (σ • p) (hσp_le.trans h40σ_str)
          have hright := huinv_right (σ • p) hσp_rv
          have h1_eq : S_loc (T_L p) 1 = σ * p 0 := congrArg (fun w : Euc 2 => w 0) hright
          have h3_eq : S_loc (T_L p) 3 = σ * p 1 := congrArg (fun w : Euc 2 => w 1) hright
          have hv13_eq : WithLp.toLp 2 ![σ * p 0, σ * p 1] = σ • p := by ext i; fin_cases i <;> simp
          ext k; fin_cases k
          · change (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) 0 = S_loc (T_L p) 0
            simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
              WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
              Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, fig15_9Stretch_one hslen_pos,
              fig15_9CutZ2_one (t := 1) (by norm_num), one_mul, hv13_eq]
            rw [hgt0_p]
          · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, h1_eq]
          · change (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) 2 = S_loc (T_L p) 2
            simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
              WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
              Matrix.head_cons, Matrix.tail_cons, fig15_9Stretch_one hslen_pos,
              fig15_9CutZ2_one (t := 1) (by norm_num), one_mul, hv13_eq]
            rw [hgt2_p]; change 1 + (S_loc (T_L p) 2 - 1) = S_loc (T_L p) 2; ring
          · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, h3_eq]
        have hTL_in_cl : T_L p ∈ Metric.closedBall b_r r_u :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hru_pos])
            (hrh_maps (σ • p) (mem_closedBall_zero_iff.mpr (hσp_le.trans h40σ_rh))))
        have hfS_p : f_S (T_L p) = E_q (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]) := by
          calc f_S (T_L p) = e_a.symm (S_loc (T_L p)) := (e_a.left_inv (hfu_cl_good (T_L p) hTL_in_cl).1).symm
            _ = e_a.symm (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) := by rw [hEm_p]
            _ = E_raw (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) :=
                hea_symm _ (Metric.thickening_mono hρgood_le_inj K_seg
                  (hEmodel_maps _ (Metric.closedBall_subset_closedBall (by norm_num) hzp_38)))
        have hΦp_ball40 : sheetS p ∈ Metric.ball (0 : Euc4) 40 := by
          rw [Metric.mem_ball, dist_zero_right]
          have hst : |1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))| ≤ 1 := abs_le.mpr
            ⟨by linarith only [Real.smoothTransition.le_one (1 - (p 0 ^ 2 + p 1 ^ 2))],
             by linarith only [Real.smoothTransition.nonneg (1 - (p 0 ^ 2 + p 1 ^ 2))]⟩
          have hsq : ‖sheetS p‖ ^ 2 = ‖p‖ ^ 2 + (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [sheetS, Real.norm_eq_abs, sq_abs]; ring
          have hst2 : (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith only [abs_nonneg (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))), hst]
          nlinarith only [norm_nonneg (sheetS p), norm_nonneg p, hpn, hsq, hst2]
        change e_Eq (Ψ_q (f_S (T_L p))) = sheetS p
        rw [hfS_p, hΨq_on _ hzp_38, hΦ15_sheet (p 0) (p 1)]
        exact heEq_apply (sheetS p) hΦp_ball40
      have hR_ev : ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) =ᶠ[𝓝 pF] sheetF := by
        have hpF_lt2 : ‖pF‖ < 2 := by
          have hsq : ‖pF‖ ^ 2 = 1 / 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
            simp only [pF, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
          nlinarith only [norm_nonneg pF, hsq]
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hpF_lt2))] with q hq
        have hqn : ‖q‖ < 2 := by rwa [Metric.mem_ball, dist_zero_right] at hq
        have hq0 : |q 0| < 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q 0).trans_lt hqn
        have hq1 : |q 1| < 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q 1).trans_lt hqn
        have hTR0 : |(T_R q) 0| ≤ 1 + W.r_top / 8 := by
          change |a_r 0 + c + σ * q 0| ≤ 1 + W.r_top / 8
          calc |a_r 0 + c + σ * q 0| ≤ |a_r 0 + c| + |σ * q 0| := abs_add_le _ _
            _ = |a_r 0 + c| + σ * |q 0| := by rw [abs_mul, abs_of_pos hσ_pos]
            _ ≤ |a_r 0 + c| + 2 * σ := by nlinarith only [hσ_pos, hq0]
            _ ≤ 1 + W.r_top / 8 := by linarith only [h40σ_s, hσ_pos, W.hrtop_pos]
        have hTR1 : |(T_R q) 1| ≤ W.r_top / 8 := by
          change |σ * q 1| ≤ W.r_top / 8; rw [abs_mul, abs_of_pos hσ_pos]
          nlinarith only [h40σ_rtop, hq1, hσ_pos, W.hrtop_pos]
        have hEq_q : Φ_col (parabSheetF (T_R q)) = E_q (sheetF q) := by
          rw [hF_eq_Ψ (T_R q) hTR0 hTR1]
          change W.Ψ_W (parabSheetF (T_R q)) = W.Ψ_W (T_arc4 (E_model (sheetF q)))
          congr 1; ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
            fig15_9Stretch_zero hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), T_arc4, fig15_9ArcMap4D,
            parabGuidingArcDiffeo, parabSheetF, T_R, sheetF]
        have hshF_40 : sheetF q ∈ Metric.ball (0 : Euc4) 40 := by
          rw [Metric.mem_ball, dist_zero_right]
          have hsq : ‖sheetF q‖ ^ 2 = ‖q‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [sheetF, Real.norm_eq_abs, sq_abs]
          nlinarith only [norm_nonneg (sheetF q), norm_nonneg q, hqn, hsq]
        change e_Eq (Φ_col (parabSheetF (T_R q))) = sheetF q
        rw [hEq_q]; exact heEq_apply (sheetF q) hshF_40
      have hts_sheet : transverseSign (show 2 + 2 = 4 by norm_num)
          ((e_Eq ∘ (Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
          if sgn = 1 then (1 : ℤ) else -1 := by
        have hcongr : transverseDiffMap (show 2 + 2 = 4 by norm_num)
            ((e_Eq ∘ (Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
            transverseDiffMap (show 2 + 2 = 4 by norm_num) sheetS sheetF pS pF := by
          ext v; simp [transverseDiffMap, hL_ev.fderiv_eq, hR_ev.fderiv_eq]
        unfold transverseSign; rw [hcongr]; exact transverseSign_fig15_9_sheets sgn hsgn
      have h1 := transverseSign_comp_left_eq (f₁ := e_Eq ∘ (Ψ_q ∘ f_S))
        (f₂ := (e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) (T := T_L) (x₁ := pS) (x₂ := pF) hL_diff hTL_diff hdet_TL_ne
      have h2 := transverseSign_comp_right_eq (f₁ := e_Eq ∘ (Ψ_q ∘ f_S))
        (f₂ := e_Eq ∘ (Φ_col ∘ parabSheetF)) (T := T_R) (x₁ := T_L pS) (x₂ := pF) hR_diff (hTR_cd.differentiable (by simp) pF) hdet_TR_pos.ne'
      rw [h1, h2, ite_eq_left hdet_TR_pos, one_mul, hTL_pS, hTR_pF] at hts_sheet
      have hts_ne : transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hts_sheet; omega
      have hcs_ne : orient.chartSign e_Eq (Ψ_q (f_S u_s)) ≠ 0 := by
        rcases orient.chartSign_eq_pm_one e_Eq heEq_max (Ψ_q (f_S u_s)) hu_in_src with h | h <;> omega
      exact mul_ne_zero hcs_ne hts_ne
    intro _
    have hts_ne0 : transverseSign (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 ((Ψ_q ∘ f_S) u_s) ∘ (Ψ_q ∘ f_S))
        (chartAt Euc4 ((Ψ_q ∘ f_S) u_s) ∘ (Φ_col ∘ parabSheetF)) u_s q_s ≠ 0 := by
      unfold manifoldTransverseSign4D at hsign_ne
      exact fun hz => hsign_ne (mul_eq_zero_of_right _ (by convert hz))
    unfold transverseSign at hts_ne0
    have hdet_ne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 ((Ψ_q ∘ f_S) u_s) ∘ (Ψ_q ∘ f_S))
        (chartAt Euc4 ((Ψ_q ∘ f_S) u_s) ∘ (Φ_col ∘ parabSheetF)) u_s q_s).toLinearMap ≠ 0 := by
      intro h0; simp only [h0, lt_irrefl, ↓reduceIte] at hts_ne0; exact hts_ne0 rfl
    exact (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) _ _ _ _).mp hdet_ne
  -- Uniqueness of `(u_pos, q_pos)` and `(u_neg, q_neg)` in `K_supp`:
  have huniq_F : ∀ u ∈ Metric.closedBall b_r r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      Ψ_q (f_S u) = Φ_col (parabSheetF q) → Ψ_q (f_S u) ∈ K_supp →
      (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg) := by
    intro u hu q hq0 hq1 hFeq hInK
    have hfu_in_K : f_S u ∈ K_supp := by
      by_contra hnot; rw [(hΨq_out (f_S u) hnot).1] at hInK; exact hnot hInK
    rcases hfu_in_K with ⟨z, hz, hfeq⟩
    obtain ⟨hz0, hz2, hu_eq⟩ := hfS_on_Ksupp u hu z hz hfeq.symm
    have hΨ_val : Ψ_q (f_S u) = E_q (Φ15 z) := by
      rw [← hfeq]; exact hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)
    have hΦz_36 : Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 := by
      by_contra hnot
      have := (hΦ15_supp (Φ15 z) hnot).2; rw [Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
    have hq_not_far : parabSheetF q ∈ T_arc4 '' Metric.thickening ρ_inj' K_seg := by
      by_contra hnot
      have hFk : Φ_col (parabSheetF q) ∈ K_supp := by rwa [← hFeq]
      exact (hKsupp_sub_good hFk).2 ⟨q, ⟨hq0, hq1, hnot⟩, rfl⟩
    rcases hq_not_far with ⟨w, hw_th, hw_eq⟩
    have hF_Eraw : Φ_col (parabSheetF q) = E_raw w := by
      rw [hF_eq_Ψ q hq0 hq1]; change W.Ψ_W (parabSheetF q) = W.Ψ_W (T_arc4 w); rw [hw_eq]
    have hEm_eq_w : E_model (Φ15 z) = w :=
      hρinj'_inj (Metric.thickening_mono hρgood_le_inj K_seg
        (hEmodel_maps (Φ15 z) (Metric.closedBall_subset_closedBall (by norm_num) hΦz_36))) hw_th
        (hΨ_val.symm.trans (hFeq.trans hF_Eraw))
    have hw_inv : w = T_arc4Inv (parabSheetF q) := by
      have := congrArg T_arc4Inv hw_eq; dsimp only [T_arc4Inv, T_arc4] at this
      rw [fig15_9ArcMap4D_left_inv hL_pos c] at this; exact this
    have hw2 : w 2 = 0 := by rw [hw_inv]; simp [T_arc4Inv, fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, parabSheetF]
    have hw3 : w 3 = 0 := by rw [hw_inv]; simp [T_arc4Inv, fig15_9ArcMap4DInv, parabSheetF]
    have hΦ3 : (Φ15 z) 3 = 0 := by
      have h := congrArg (fun x : Euc4 => x 3) hEm_eq_w
      simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hw3] at h
      exact (mul_eq_zero.mp h).resolve_left hσ_pos.ne'
    have hΦ2 : (Φ15 z) 2 = 0 := by
      have h := congrArg (fun x : Euc4 => x 2) hEm_eq_w
      have hstr0 : fig15_9Stretch s_len ((Φ15 z) 2) = 0 := by
        have hmono : StrictMono (fun t : ℝ => t + fig15_9CutZ2 t * gt₂ (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3])) := by
          refine strictMono_of_deriv_pos fun t => ?_
          have hd : HasDerivAt (fun τ : ℝ => τ + fig15_9CutZ2 τ * gt₂ (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]))
              (1 + deriv fig15_9CutZ2 t * gt₂ (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3])) t :=
            (hasDerivAt_id t).fun_add (((fig15_9CutZ2_contDiff.differentiable (by simp) t).hasDerivAt).mul_const _)
          rw [hd.deriv]; linarith only [(abs_le.mp (hderiv_small t (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]))).1]
        apply hmono.injective; dsimp only
        rw [fig15_9CutZ2_zero (t := 0) (by norm_num), zero_mul, add_zero, ← hw2]
        simpa [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D] using h
      exact (fig15_9Stretch_strictMono hslen_pos).injective (hstr0.trans (fig15_9Stretch_zero hslen_pos).symm)
    have hΦz_mem : Φ15 z ∈ ({WithLp.toLp 2 ![(0 : ℝ), fingerRoot, 0, 0], WithLp.toLp 2 ![(0 : ℝ), -fingerRoot, 0, 0]} : Set Euc4) := by
      rw [← hΦ15_inter]; exact ⟨⟨z, ⟨hz0, hz2⟩, rfl⟩, ⟨hΦ2, hΦ3⟩⟩
    have hz_coord1 : z 1 = (Φ15 z) 1 ∧ z 3 = (Φ15 z) 3 := by
      have h := hΦ15_sheet (z 1) (z 3)
      have hz_eq : z = WithLp.toLp 2 ![(0 : ℝ), z 1, 1, z 3] := by ext k; fin_cases k <;> simp [hz0, hz2]
      rw [hz_eq, h]; simp
    have hq_from_Φ : q = WithLp.toLp 2 ![a_r 0 + c + σ * (Φ15 z) 0, σ * (Φ15 z) 1] := by
      have h0 := congrArg (fun x : Euc4 => x 0) hEm_eq_w
      have h1 := congrArg (fun x : Euc4 => x 1) hEm_eq_w
      rw [hw_inv] at h0 h1
      simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        hΦ2, fig15_9Stretch_zero hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), zero_mul, add_zero,
        T_arc4Inv, fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, parabSheetF, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, sub_self, zero_div, sub_zero, mul_one] at h0 h1
      ext k; fin_cases k
      · change q 0 = a_r 0 + c + σ * (Φ15 z) 0; linarith only [h0]
      · change q 1 = σ * (Φ15 z) 1; linarith only [h1]
    rcases hΦz_mem with hpos_eq | hneg_eq
    · left
      have hz1 : z 1 = fingerRoot := by rw [hz_coord1.1, hpos_eq]; rfl
      have hz3 : z 3 = 0 := by rw [hz_coord1.2, hpos_eq]; rfl
      exact ⟨by rw [hu_eq, hz1, hz3, mul_zero], by rw [hq_from_Φ, hpos_eq]; ext k; fin_cases k <;> simp [q_pos]⟩
    · right
      have hz1 : z 1 = -fingerRoot := by rw [hz_coord1.1, hneg_eq]; rfl
      have hz3 : z 3 = 0 := by rw [hz_coord1.2, hneg_eq]; rfl
      exact ⟨by rw [hu_eq, hz1, hz3, mul_zero, mul_neg], by rw [hq_from_Φ, hneg_eq]; ext k; fin_cases k <;> simp [q_neg]⟩
  -- Package Steps 1–7 cleanly:
  have hΨfS_ev_W : ∀ u ∈ Metric.ball b_r (r_u / 2), (Ψ_q ∘ W.wCore) =ᶠ[𝓝 u] (Ψ_q ∘ f_S) := fun u hu => by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with x hx
    exact congrArg Ψ_q (hfS_eq_on x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball ((half_le_self hru_pos.le).trans hru_le_b02) hx))).symm
  have hW_tr_pos : IsManifoldTransverseAt 4 (Ψ_q ∘ W.wCore) (Φ_col ∘ parabSheetF) u_pos q_pos := by
    have h0 := htr_sgn 1 (Or.inl rfl)
    dsimp only at h0; rw [hu_pos_eq, hq_pos_eq] at h0
    have hev := hΨfS_ev_W u_pos hpos_d.1
    unfold IsManifoldTransverseAt at h0 ⊢
    intro hEq
    have hpt : (Ψ_q ∘ W.wCore) u_pos = (Ψ_q ∘ f_S) u_pos := hev.eq_of_nhds
    rw [hpt] at hEq ⊢
    have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hev.fun_comp (chartAt Euc4 ((Ψ_q ∘ f_S) u_pos)))
    dsimp only at h0 ⊢; rw [hfd]; exact h0 hEq
  have hW_tr_neg : IsManifoldTransverseAt 4 (Ψ_q ∘ W.wCore) (Φ_col ∘ parabSheetF) u_neg q_neg := by
    have h0 := htr_sgn (-1) (Or.inr rfl)
    dsimp only at h0; rw [hu_neg_eq, hq_neg_eq] at h0
    have hev := hΨfS_ev_W u_neg hneg_d.1
    unfold IsManifoldTransverseAt at h0 ⊢
    intro hEq
    have hpt : (Ψ_q ∘ W.wCore) u_neg = (Ψ_q ∘ f_S) u_neg := hev.eq_of_nhds
    rw [hpt] at hEq ⊢
    have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hev.fun_comp (chartAt Euc4 ((Ψ_q ∘ f_S) u_neg)))
    dsimp only at h0 ⊢; rw [hfd]; exact h0 hEq
  have huniq_F_out : ∀ p ∈ parabLensInt2D, p ∉ Metric.ball b_r r_u →
      ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → W.wCore p ∈ K_supp → False := by
    intro p hp hpB q hq0 hq1 hFeq hInK
    rcases hInK with ⟨z, hz, hz_eq⟩
    have hq_not_far : parabSheetF q ∈ T_arc4 '' Metric.thickening ρ_inj' K_seg := by
      by_contra hnot
      have hFk : Φ_col (parabSheetF q) ∈ K_supp := by rw [← hFeq]; exact ⟨z, hz, hz_eq⟩
      exact (hKsupp_sub_good hFk).2 ⟨q, ⟨hq0, hq1, hnot⟩, rfl⟩
    rcases hq_not_far with ⟨wq, hwq_th, hwq_eq⟩
    have hF_Eraw : Φ_col (parabSheetF q) = E_raw wq := by
      rw [hF_eq_Ψ q hq0 hq1]; change W.Ψ_W (parabSheetF q) = W.Ψ_W (T_arc4 wq); rw [hwq_eq]
    have hEm_eq_wq : E_model z = wq :=
      hρinj'_inj (Metric.thickening_mono hρgood_le_inj K_seg
        (hEmodel_maps z (Metric.closedBall_subset_closedBall (by norm_num) hz))) hwq_th
        (hz_eq.trans (hFeq.trans hF_Eraw))
    by_cases hp_inB : p ∈ Metric.ball b_r (r_u1 / 2)
    · have hp_le_b02 : p ∈ Metric.closedBall b_r (r_b0 / 2) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball ((half_le_self hru1_pos.le).trans hru1_le) hp_inB)
      have hfp : f_S p = E_q z := (hfS_eq_on p hp_le_b02).trans hz_eq.symm
      have hEm_th : E_model z ∈ Metric.thickening ρ_inj' K_seg :=
        Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z (Metric.closedBall_subset_closedBall (by norm_num) hz))
      have hSloc_p : S_loc p = E_model z := by
        change e_a (f_S p) = E_model z; rw [hfp]; exact hea_apply _ hEm_th
      have hv13_norm : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ≤ 40 * σ := by
        have hzn : ‖z‖ ≤ 36 := mem_closedBall_zero_iff.mp hz
        have hsq : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have h1' : (σ * z 1) ^ 2 + (σ * z 3) ^ 2 = σ ^ 2 * (z 1 ^ 2 + z 3 ^ 2) := by ring
          rw [h1']; nlinarith only [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg σ]
        have hsq2 : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
          have hz2 : ‖z‖ ^ 2 ≤ 40 ^ 2 := by nlinarith only [norm_nonneg z, hzn]
          calc _ ≤ σ ^ 2 * ‖z‖ ^ 2 := hsq
            _ ≤ σ ^ 2 * 40 ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg σ)
            _ = (40 * σ) ^ 2 := by ring
        nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * z 1, σ * z 3]), hσ_pos, hsq2]
      have hv13_ball : WithLp.toLp 2 ![σ * z 1, σ * z 3] ∈ Metric.ball (0 : Euc 2) r_v := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1' : ρ_str ≤ r_v1 / 4 := min_le_left _ _
        linarith only [hv13_norm, h40σ_str, h1', hrv1_le, hrv1_pos]
      have hπp : π₁₃ p = WithLp.toLp 2 ![σ * z 1, σ * z 3] := by
        ext i; fin_cases i <;> simp [π₁₃, hSloc_p, E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D]
      have hp_eq_inv : p = u_inv (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
        rw [← hπp]
        exact (huinv_left p (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hru1_pos.le) hp_inB))
          (by rw [hπp]; exact hv13_ball)).symm
      exact hpB (Metric.ball_subset_ball (half_le_self hru_pos.le)
        (hp_eq_inv ▸ hrh_maps _ (mem_closedBall_zero_iff.mpr (hv13_norm.trans h40σ_rh))))
    · have hp_not_far : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ T_arc4 '' Metric.thickening ρ_inj' K_seg := by
        by_contra hnot
        exact (hKsupp_sub_good ⟨z, hz, hz_eq⟩).1.2 ⟨p, ⟨⟨parabLensInt2D_subset_parabLens2D hp, hnot⟩, hp_inB⟩, rfl⟩
      rcases hp_not_far with ⟨wp, hwp_th, hwp_eq⟩
      have hWp_Eraw : W.wCore p = E_raw wp := by
        change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = W.Ψ_W (T_arc4 wp); rw [hwp_eq]
      have hwp_eq_wq : wp = wq := hρinj'_inj hwp_th hwq_th (hWp_Eraw.symm.trans (hFeq.trans hF_Eraw))
      have h2p : wp 2 = (p 1 - (p 0 ^ 2 - 1)) / (a_r 1 - (a_r 0 ^ 2 - 1)) := by
        have := congrArg T_arc4Inv hwp_eq; dsimp only [T_arc4Inv, T_arc4] at this
        rw [fig15_9ArcMap4D_left_inv hL_pos c] at this
        have h2 := congrArg (fun x : Euc4 => x 2) this
        simpa [fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv] using h2
      have h2q : wq 2 = 0 := by
        have := congrArg T_arc4Inv hwq_eq; dsimp only [T_arc4Inv, T_arc4] at this
        rw [fig15_9ArcMap4D_left_inv hL_pos c] at this
        have h2 := congrArg (fun x : Euc4 => x 2) this
        simpa [fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, parabSheetF] using h2
      rw [hwp_eq_wq, h2q] at h2p
      have hpos : 0 < (p 1 - (p 0 ^ 2 - 1)) / (a_r 1 - (a_r 0 ^ 2 - 1)) :=
        div_pos (by linarith [hp.2.1]) hL_pos
      linarith
  refine ⟨Ψ_q, K_supp, r_b0, r_u, σ, u_pos, u_neg, q_pos, q_neg,
    hru_pos, hru_lt_b0, hσ_pos, h40σ_rtop,
    hΨq_sm, hΨq_symm_sm, hΨq_out,
    hKsupp_cpt, hKsupp_U, hKsupp_disj_avoid, hKsupp_sub_W, hKsupp_maps,
    ⟨hrb0_sub.1, hrb0_sub.2.1, hrb0_sub.2.2.1, hrb0_sub.2.2.2.1, hrb0_sub.2.2.2.2.2⟩,
    hKsupp_in_half, hdisj_W_off,
    hpos_d.1, hneg_d.1, hupos_ne,
    by simpa [q_pos] using hsc_lt1, by simpa [q_neg] using hsc_lt1,
    rfl, rfl, hqpos_ne,
    ?_, ?_, hW_tr_pos, hW_tr_neg, ?_, huniq_F_out⟩
  · rw [← hfS_eq_on u_pos (Metric.ball_subset_closedBall (Metric.ball_subset_ball ((half_le_self hru_pos.le).trans hru_le_b02) hpos_d.1))]
    exact hpos_d.2.2.2.1
  · rw [← hfS_eq_on u_neg (Metric.ball_subset_closedBall (Metric.ball_subset_ball ((half_le_self hru_pos.le).trans hru_le_b02) hneg_d.1))]
    exact hneg_d.2.2.2.1
  · intro p hp q hq0 hq1 hFeq hInK
    rw [← hfS_eq_on p (Metric.closedBall_subset_closedBall hru_le_b02 hp)] at hFeq hInK
    exact huniq_F p hp q hq0 hq1 hFeq hInK

set_option maxHeartbeats 2400000 in
/-- **Single Self-Double-Point Fig. 15.9 Push-Down (`close3_push_one_self_dp_to_lower`)**:
Given a triple-point-free `W : FramedWhitneyDiscOnCollar4D` and one interior self-double point
`(a_r, b_r)` (`a_r ≠ b_r`, `W.wCore a_r = W.wCore b_r`), pushes a tiny patch `ball b_r r_u` of
`W.Ψ_W` down across `parabSheetF` by lifting `fig15_9_diffeo_4d`, producing an updated
`W' : FramedWhitneyDiscOnCollar4D` that:
1. Stays inside `W.Ψ_W '' Metric.thickening W.r_W parabLens4D` (preserving `disj_K` and `small`),
2. Modifies `W` ONLY inside a compact tube `K_supp ⊆ U_nbhd ∩ W.Ψ_W '' thickening W.r_W parabLens4D`
   disjoint from `K_avoid` (e.g., all `𝒜`-caps, `parabSheetG`, `P_keep`, foreign `ℬ`-caps),
3. Strictly deletes `(a_r, b_r)` and `(b_r, a_r)` from the self-double-point set (creating ZERO
   new self-double points and ZERO triple points!),
4. Adds ONLY 2 explicit transverse hits `(u_pos, q_pos)` and `(u_neg, q_neg)` with `Φ_col ∘ parabSheetF`,
   both at `|q 1| = σ * fingerRoot > W'.r_top / 8 > 0`! -/
theorem close3_push_one_self_dp_to_lower
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {a_r b_r : Euc 2} (ha_int : a_r ∈ parabLensInt2D) (hb_int : b_r ∈ parabLensInt2D)
    (hab_ne : a_r ≠ b_r) (hab_eq : W.wCore a_r = W.wCore b_r)
    (hNoTriple : ∀ p ∈ parabLens2D, ∀ q₁ ∈ parabLens2D, ∀ q₂ ∈ parabLens2D,
      p ≠ q₁ → p ≠ q₂ → q₁ ≠ q₂ → W.wCore p = W.wCore q₁ → W.wCore p ≠ W.wCore q₂)
    (hb_inner : b_r ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8))
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite) (ha_Z : a_r ∉ Z_W) (hb_Z : b_r ∉ Z_W)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → p ∉ Z_W → W.wCore p ∈ U_nbhd) :
    ∃ (W' : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
      (K_supp : Set M) (r_u : ℝ) (u_pos u_neg q_pos q_neg : Euc 2),
      0 < r_u ∧ W'.m = W.m ∧ W'.ε = W.ε ∧ W'.lam_box = W.lam_box ∧
      W'.r_W ≤ W.r_W ∧ W'.r_top ≤ W.r_top ∧
      Metric.ball b_r r_u ⊆ parabLensInt2D ∧
      Disjoint (Metric.ball b_r r_u) Z_W ∧
      IsCompact K_supp ∧ K_supp ⊆ U_nbhd ∧ Disjoint K_supp K_avoid ∧
      K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      W'.Ψ_W '' Metric.thickening W'.r_W parabLens4D ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ p ∈ parabLens2D, p ∉ Metric.ball b_r (r_u / 2) → W'.wCore p = W.wCore p) ∧
      (∀ p ∈ parabLens2D, W'.wCore p = W.wCore p ∨ W'.wCore p ∈ K_supp) ∧
      (∀ p ∈ parabLens2D, p ∈ Metric.ball b_r r_u → W'.wCore p ∉ K_avoid) ∧
      (∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q → W'.wCore p = W'.wCore q → p ∉ Metric.ball b_r r_u) ∧
      ({pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
          pq.1 ≠ pq.2 ∧ W'.wCore pq.1 = W'.wCore pq.2} ⊆
        {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
          pq.1 ≠ pq.2 ∧ W.wCore pq.1 = W.wCore pq.2} \ {(a_r, b_r), (b_r, a_r)}) ∧
      (∀ p ∈ parabLens2D, ∀ q₁ ∈ parabLens2D, ∀ q₂ ∈ parabLens2D,
        p ≠ q₁ → p ≠ q₂ → q₁ ≠ q₂ → W'.wCore p = W'.wCore q₁ → W'.wCore p ≠ W'.wCore q₂) ∧
      u_pos ∈ Metric.ball b_r (r_u / 2) ∧ u_neg ∈ Metric.ball b_r (r_u / 2) ∧ u_pos ≠ u_neg ∧
      |q_pos 0| < 1 ∧ |q_neg 0| < 1 ∧
      W'.r_top / 8 < |q_pos 1| ∧ |q_pos 1| < W.r_top / 16 ∧
      W'.r_top / 8 < |q_neg 1| ∧ |q_neg 1| < W.r_top / 16 ∧ q_pos ≠ q_neg ∧
      W'.wCore u_pos = Φ_col (parabSheetF q_pos) ∧
      W'.wCore u_neg = Φ_col (parabSheetF q_neg) ∧
      IsManifoldTransverseAt 4 W'.wCore (Φ_col ∘ parabSheetF) u_pos q_pos ∧
      IsManifoldTransverseAt 4 W'.wCore (Φ_col ∘ parabSheetF) u_neg q_neg ∧
      (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        W'.wCore p = Φ_col (parabSheetF q) → W'.wCore p ∈ K_supp →
        (p = u_pos ∧ q = q_pos) ∨ (p = u_neg ∧ q = q_neg)) ∧
      (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W'.r_top / 8 → |q 1| ≤ W'.r_top / 8 →
        W'.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W) := by
  classical
  obtain ⟨Ψ_q, K_supp, r_b0, r_u, σ, u_pos, u_neg, q_pos, q_neg,
    hru_pos, hru_lt_b0, hσ_pos, h40σ_rtop,
    hΨq_sm, hΨq_symm_sm, hΨq_out,
    hKsupp_cpt, hKsupp_U, hKsupp_disj_avoid, hKsupp_sub_W, hKsupp_maps,
    ⟨hrb0_int, hrb0_inner, hrb0_inj, hrb0_dpZ, hrb0_avoid⟩,
    hKsupp_in_half, hdisj_W_off,
    hupos_ball, huneg_ball, hupos_ne,
    hqpos0, hqneg0, hqpos1, hqneg1, hqpos_ne,
    hΨq_upos, hΨq_uneg, hΨq_tr_pos, hΨq_tr_neg, huniq_F_W, huniq_F_out⟩ :=
    close3_push_one_self_dp_diffeo W hρc0 hρc1 hΦ_inj orient ha_int hb_int hab_ne hab_eq
      hNoTriple hb_inner hZ_fin ha_Z hb_Z hK_cl hK_disj_W hF_disj_W hU_open hU_cov_W
  have hfr_lt1 : fingerRoot < 1 := by have hsq := fingerRoot_sq; nlinarith [fingerRoot_pos]
  -- Step 8: Patch `W.Ψ_W` by `Ψ_q ∘ W.Ψ_W` on `ball b_r (7 * r_u / 8)` with `r_W'` tiny!
  let A_ann2 : Set (Euc 2) := {p : Euc 2 | 3 * r_u / 4 ≤ ‖p - b_r‖ ∧ ‖p - b_r‖ ≤ r_u}
  have hAann2_cpt : IsCompact A_ann2 :=
    (isCompact_closedBall b_r r_u).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
      (fun p hp => by rw [Metric.mem_closedBall, dist_eq_norm]; exact hp.2)
  let A_ann4 : Set Euc4 := (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) '' A_ann2
  have hAann4_cpt : IsCompact A_ann4 := hAann2_cpt.image close3_embed24_contDiff.continuous
  have hAann4_sub : A_ann4 ⊆ Metric.thickening W.r_W parabLens4D ∩ W.Ψ_W ⁻¹' K_suppᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    have hp_cl : p ∈ Metric.closedBall b_r r_u := by rw [Metric.mem_closedBall, dist_eq_norm]; exact hp.2
    have hp_int := hrb0_int (Metric.closedBall_subset_closedBall hru_lt_b0.le hp_cl)
    refine ⟨Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨rfl, rfl, hp_int.1.le, hp_int.2.1.le, hp_int.2.2.le⟩, ?_⟩
    intro hK
    have hlt := Metric.mem_ball.mp (hKsupp_in_half p hp_cl hK)
    rw [dist_eq_norm] at hlt; linarith [hp.1, hru_pos]
  obtain ⟨r_ann, hrann_pos, hrann_sub⟩ := hAann4_cpt.exists_thickening_subset_open
    (W.contMDiffOn_Ψ.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKsupp_cpt.isClosed.isOpen_compl)
    hAann4_sub
  have hbdry4_off_br : parabLensBdry4D ⊆ {z : Euc4 | r_u < ‖WithLp.toLp 2 ![z 1, z 2] - b_r‖} := by
    intro z hz
    by_contra hle
    have hle' : ‖WithLp.toLp 2 ![z 1, z 2] - b_r‖ ≤ r_u := not_lt.mp hle
    have hmem : WithLp.toLp 2 ![z 1, z 2] ∈ parabLensInt2D :=
      hrb0_int (Metric.closedBall_subset_closedBall hru_lt_b0.le (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hle'))
    rcases hz.2.2.2 with hlo | hhi
    · have := hmem.2.1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this; linarith
    · have := hmem.2.2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this; linarith
  have hproj12_cont : Continuous (fun z : Euc4 => WithLp.toLp 2 ![z 1, z 2]) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
  obtain ⟨r_bdry, hrbdry_pos, hrbdry_sub⟩ := close3_isCompact_parabLensBdry4D.exists_thickening_subset_open
    (isOpen_lt continuous_const (hproj12_cont.sub continuous_const).norm) hbdry4_off_br
  let r_W' : ℝ := min W.r_W (r_ann / 2)
  have hrW'_pos : 0 < r_W' := lt_min W.hrW_pos (half_pos hrann_pos)
  have hrW'_le : r_W' ≤ W.r_W := min_le_left _ _
  let r_top' : ℝ := min W.r_top (min r_W' (min (σ * fingerRoot) r_bdry))
  have hrtop'_pos : 0 < r_top' := lt_min W.hrtop_pos (lt_min hrW'_pos (lt_min (mul_pos hσ_pos fingerRoot_pos) hrbdry_pos))
  have hrtop'_le_W : r_top' ≤ W.r_top := min_le_left _ _
  have hrtop'_le_rW' : r_top' ≤ r_W' := (min_le_right _ _).trans (min_le_left _ _)
  have hrtop'_le_fr : r_top' ≤ σ * fingerRoot := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrtop'_le_bdry : r_top' ≤ r_bdry := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let Ψ_new : Euc4 → M := fun z =>
    if ‖WithLp.toLp 2 ![z 1, z 2] - b_r‖ < 7 * r_u / 8 then Ψ_q (W.Ψ_W z) else W.Ψ_W z
  have hAnn_notK : ∀ z ∈ Metric.thickening r_W' parabLens4D,
      3 * r_u / 4 ≤ ‖WithLp.toLp 2 ![z 1, z 2] - b_r‖ → ‖WithLp.toLp 2 ![z 1, z 2] - b_r‖ ≤ r_u →
      W.Ψ_W z ∉ K_supp := by
    intro z hz hlo hhi
    obtain ⟨q, hq, hdq⟩ := Metric.mem_thickening_iff.mp hz
    have hdist : dist z (WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0]) < r_ann := by
      rw [dist_eq_norm] at hdq ⊢
      have hsq1 : ‖z - WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0]‖ ^ 2 = z 0 ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [Real.norm_eq_abs, sq_abs]
      have hsq2 : z 0 ^ 2 + z 3 ^ 2 ≤ ‖z - q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [hq.1, hq.2.1, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (z 1 - q 1), sq_nonneg (z 2 - q 2)]
      have hlt : ‖z - WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0]‖ < r_W' := by
        nlinarith [norm_nonneg (z - WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0]), norm_nonneg (z - q), hsq1, hsq2, hdq]
      exact hlt.trans_le ((min_le_right _ _).trans (half_le_self hrann_pos.le))
    have hmem : z ∈ Metric.thickening r_ann A_ann4 :=
      Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0], ⟨WithLp.toLp 2 ![z 1, z 2], ⟨hlo, hhi⟩, rfl⟩, hdist⟩
    exact (hrann_sub hmem).2
  have hΨnew_ev_in : ∀ z ∈ Metric.thickening r_W' parabLens4D,
      ‖WithLp.toLp 2 ![z 1, z 2] - b_r‖ < 7 * r_u / 8 → Ψ_new =ᶠ[𝓝 z] (Ψ_q ∘ W.Ψ_W) := fun z _ hlt => by
    filter_upwards [(isOpen_lt (hproj12_cont.sub continuous_const).norm continuous_const).mem_nhds hlt] with w hw
    have hw' : ‖WithLp.toLp 2 ![w 1, w 2] - b_r‖ < 7 * r_u / 8 := hw
    change (if ‖WithLp.toLp 2 ![w 1, w 2] - b_r‖ < 7 * r_u / 8 then Ψ_q (W.Ψ_W w) else W.Ψ_W w) = Ψ_q (W.Ψ_W w)
    rw [ite_eq_left hw']
  have hΨnew_ev_out : ∀ z ∈ Metric.thickening r_W' parabLens4D,
      3 * r_u / 4 < ‖WithLp.toLp 2 ![z 1, z 2] - b_r‖ → Ψ_new =ᶠ[𝓝 z] W.Ψ_W := fun z hz hgt => by
    let O : Set Euc4 := Metric.thickening r_W' parabLens4D ∩ {w : Euc4 | 3 * r_u / 4 < ‖WithLp.toLp 2 ![w 1, w 2] - b_r‖}
    have hOo : IsOpen O := Metric.isOpen_thickening.inter (isOpen_lt continuous_const (hproj12_cont.sub continuous_const).norm)
    filter_upwards [hOo.mem_nhds ⟨hz, hgt⟩] with w hw
    dsimp only [Ψ_new]
    split_ifs with hlt
    · exact (hΨq_out (W.Ψ_W w) (hAnn_notK w hw.1 hw.2.le (by linarith))).1
    · rfl
  have hΨnew_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_new (Metric.thickening r_W' parabLens4D) := by
    intro z hz
    have hW_at := (W.contMDiffOn_Ψ.mono (Metric.thickening_mono hrW'_le parabLens4D)).contMDiffAt
      (Metric.isOpen_thickening.mem_nhds hz)
    by_cases hlt : ‖WithLp.toLp 2 ![z 1, z 2] - b_r‖ < 7 * r_u / 8
    · exact ((hΨq_sm.contMDiffAt.comp z hW_at).congr_of_eventuallyEq (hΨnew_ev_in z hz hlt)).contMDiffWithinAt
    · exact (hW_at.congr_of_eventuallyEq (hΨnew_ev_out z hz (by linarith))).contMDiffWithinAt
  have hΨnew_bij : ∀ z ∈ Metric.thickening r_W' parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_new z) ∘ Ψ_new) z) := by
    intro z hz
    have hW_bij := W.bij_fderiv_Ψ z (Metric.thickening_mono hrW'_le parabLens4D hz)
    by_cases hlt : ‖WithLp.toLp 2 ![z 1, z 2] - b_r‖ < 7 * r_u / 8
    · have hev := hΨnew_ev_in z hz hlt
      have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hev.fun_comp (chartAt Euc4 (Ψ_new z)))
      rw [hfd]
      have hpt : Ψ_new z = Ψ_q (W.Ψ_W z) := hev.eq_of_nhds
      rw [hpt]
      have hW_at := (W.contMDiffOn_Ψ.mono (Metric.thickening_mono hrW'_le parabLens4D)).contMDiffAt
        (Metric.isOpen_thickening.mem_nhds hz)
      exact close3_diffeo_comp_bij_fderiv hΨq_sm hΨq_symm_sm hW_at hW_bij
    · have hev := hΨnew_ev_out z hz (by linarith)
      have hpt : Ψ_new z = W.Ψ_W z := hev.eq_of_nhds
      rw [hpt]
      have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hev.fun_comp (chartAt Euc4 (W.Ψ_W z)))
      rw [hfd]; exact hW_bij
  have hΨnew_img : Ψ_new '' Metric.thickening r_W' parabLens4D ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨z, hz, rfl⟩
    dsimp only [Ψ_new]
    split_ifs
    · by_cases hK : W.Ψ_W z ∈ K_supp
      · exact hKsupp_sub_W (hKsupp_maps _ hK)
      · rw [(hΨq_out (W.Ψ_W z) hK).1]
        exact ⟨z, Metric.thickening_mono hrW'_le parabLens4D hz, rfl⟩
    · exact ⟨z, Metric.thickening_mono hrW'_le parabLens4D hz, rfl⟩
  have hcore_out : ∀ p ∈ parabLens2D, p ∉ Metric.ball b_r (r_u / 2) →
      Ψ_new (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = W.wCore p := fun p _ hp => by
    dsimp only [Ψ_new, FramedWhitneyDiscOnCollar4D.wCore]
    have hp_eq : WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 1,
        (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 2] = p := by ext i; fin_cases i <;> rfl
    rw [hp_eq]
    split_ifs with hlt
    · have hp_cl : p ∈ Metric.closedBall b_r r_u := by rw [Metric.mem_closedBall, dist_eq_norm]; linarith
      have hnotK : W.wCore p ∉ K_supp := fun hK => hp (hKsupp_in_half p hp_cl hK)
      exact (hΨq_out (W.wCore p) hnotK).1
    · rfl
  have hcore_in : ∀ p ∈ Metric.ball b_r (7 * r_u / 8),
      Ψ_new (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = Ψ_q (W.wCore p) := fun p hp => by
    dsimp only [Ψ_new, FramedWhitneyDiscOnCollar4D.wCore]
    have hp_eq : WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 1,
        (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 2] = p := by ext i; fin_cases i <;> rfl
    rw [hp_eq, ite_eq_left (by simpa [Metric.mem_ball, dist_eq_norm] using hp)]
  have hcore_in_all : ∀ p ∈ Metric.ball b_r r_u,
      Ψ_new (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = Ψ_q (W.wCore p) := fun p hp => by
    by_cases hlt : p ∈ Metric.ball b_r (7 * r_u / 8)
    · exact hcore_in p hlt
    · have hp_not_half : p ∉ Metric.ball b_r (r_u / 2) := fun h => hlt (Metric.ball_subset_ball (by linarith) h)
      have hp_cl : p ∈ Metric.closedBall b_r r_u := Metric.ball_subset_closedBall hp
      have hnotK : W.wCore p ∉ K_supp := fun hK => hp_not_half (hKsupp_in_half p hp_cl hK)
      rw [hcore_out p (parabLensInt2D_subset_parabLens2D (hrb0_int (Metric.closedBall_subset_closedBall hru_lt_b0.le hp_cl))) hp_not_half,
        (hΨq_out (W.wCore p) hnotK).1]
  have hdp_sub_pt : ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q →
      Ψ_new (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = Ψ_new (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) →
      W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) ∧
      (p, q) ∉ ({(a_r, b_r), (b_r, a_r)} : Set (Euc 2 × Euc 2)) := by
    intro p hp q hq hne hEq
    by_cases hpB : p ∈ Metric.ball b_r r_u
    · by_cases hqB : q ∈ Metric.ball b_r r_u
      · rw [hcore_in_all p hpB, hcore_in_all q hqB] at hEq
        exact False.elim (hne (hrb0_inj (Metric.ball_subset_closedBall (Metric.ball_subset_ball hru_lt_b0.le hpB))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball hru_lt_b0.le hqB)) (Ψ_q.injective hEq)))
      · rw [hcore_in_all p hpB, hcore_out q hq (fun h => hqB (Metric.ball_subset_ball (half_le_self hru_pos.le) h))] at hEq
        exact False.elim (hdisj_W_off p hpB q hq hqB hEq)
    · by_cases hqB : q ∈ Metric.ball b_r r_u
      · rw [hcore_out p hp (fun h => hpB (Metric.ball_subset_ball (half_le_self hru_pos.le) h)),
          hcore_in_all q hqB] at hEq
        exact False.elim (hdisj_W_off q hqB p hp hpB hEq.symm)
      · rw [hcore_out p hp (fun h => hpB (Metric.ball_subset_ball (half_le_self hru_pos.le) h)),
          hcore_out q hq (fun h => hqB (Metric.ball_subset_ball (half_le_self hru_pos.le) h))] at hEq
        refine ⟨hEq, ?_⟩
        rintro (h1 | h2)
        · exact hqB ((Prod.mk.inj h1).2 ▸ Metric.mem_ball_self hru_pos)
        · exact hpB ((Prod.mk.inj h2).1 ▸ Metric.mem_ball_self hru_pos)
  have hdp_sub : {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
      Ψ_new (WithLp.toLp 2 ![(0 : ℝ), pq.1 0, pq.1 1, 0]) = Ψ_new (WithLp.toLp 2 ![(0 : ℝ), pq.2 0, pq.2 1, 0])} ⊆
      {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
        W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pq.1 0, pq.1 1, 0]) = W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pq.2 0, pq.2 1, 0])} \
        {(a_r, b_r), (b_r, a_r)} := by
    rintro ⟨p, q⟩ ⟨hp, hq, hne, hEq⟩
    obtain ⟨hW, hnot⟩ := hdp_sub_pt p hp q hq hne hEq
    exact ⟨⟨hp, hq, hne, hW⟩, hnot⟩
  have hrtop'_lt1 : r_top' < 1 := by linarith [hrtop'_le_W, W.hrtop_lt, W.hlam_lt]
  -- Build literal `W' : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col` (abstracted to avoid whnf unfolding)!
  have hW'_ex : ∃ W' : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col,
      W'.m = W.m ∧ W'.ε = W.ε ∧ W'.lam_box = W.lam_box ∧ W'.r_W = r_W' ∧ W'.r_top = r_top' ∧ W'.Ψ_W = Ψ_new := by
    refine ⟨{
      m := W.m
      ε := W.ε
      lam_box := W.lam_box
      r_W := r_W'
      r_top := r_top'
      hε_pos := W.hε_pos
      hε_le := W.hε_le
      hlam_pos := W.hlam_pos
      hlam_lt := W.hlam_lt
      hrW_pos := hrW'_pos
      hrW_lt := hrW'_le.trans_lt W.hrW_lt
      hrtop_pos := hrtop'_pos
      hrtop_le := hrtop'_le_rW'
      hrtop_lt := hrtop'_le_W.trans_lt W.hrtop_lt
      Ψ_W := Ψ_new
      contMDiffOn_Ψ := hΨnew_sm
      bij_fderiv_Ψ := hΨnew_bij
      eq_topTwist_near_bdry := fun z hz => by
        have hgt : r_u < ‖WithLp.toLp 2 ![z 1, z 2] - b_r‖ :=
          hrbdry_sub (Metric.thickening_mono hrtop'_le_bdry parabLensBdry4D hz)
        have hnot : ¬ ‖WithLp.toLp 2 ![z 1, z 2] - b_r‖ < 7 * r_u / 8 := by linarith
        dsimp only [Ψ_new]; rw [ite_eq_right hnot]
        exact W.eq_topTwist_near_bdry z (Metric.thickening_mono hrtop'_le_W parabLensBdry4D hz)
      eq_parabSheetF := fun s t hs ht => by
        have hmem := close3_parabSheetF_mem_thickening hrtop'_pos hrtop'_lt1 hs ht
        have hgt : r_u < ‖WithLp.toLp 2 ![(parabSheetF (WithLp.toLp 2 ![s, t])) 1,
            (parabSheetF (WithLp.toLp 2 ![s, t])) 2] - b_r‖ :=
          hrbdry_sub (Metric.thickening_mono hrtop'_le_bdry parabLensBdry4D hmem)
        dsimp only [Ψ_new]; rw [ite_eq_right (by linarith)]
        exact W.eq_parabSheetF s t (hs.trans (by linarith)) (ht.trans_le (by linarith))
      eq_parabSheetG := fun t s hs ht => by
        have hmem := close3_parabSheetG_mem_thickening hrtop'_pos hrtop'_lt1 hs ht
        have hgt : r_u < ‖WithLp.toLp 2 ![(parabSheetG (WithLp.toLp 2 ![t, s])) 1,
            (parabSheetG (WithLp.toLp 2 ![t, s])) 2] - b_r‖ :=
          hrbdry_sub (Metric.thickening_mono hrtop'_le_bdry parabLensBdry4D hmem)
        dsimp only [Ψ_new]; rw [ite_eq_right (by linarith)]
        exact W.eq_parabSheetG t s (hs.trans (by linarith)) (ht.trans_le (by linarith))
      disj_K := W.disj_K.mono_left hΨnew_img
      small := W.small.mono hΨnew_img
      core_imm := fun p hp => by
        have hz : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ Metric.thickening r_W' parabLens4D :=
          Metric.self_subset_thickening hrW'_pos parabLens4D ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩
        have hbij := hΨnew_bij _ hz
        have hdiff1 : DifferentiableAt ℝ (chartAt Euc4 (Ψ_new (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∘ Ψ_new)
            (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
          have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Ψ_new (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])))
              (Ψ_new (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
            contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
          exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (hΨnew_sm.contMDiffAt
            (Metric.isOpen_thickening.mem_nhds hz)))).differentiableAt (by simp)
        have hdiff2 : DifferentiableAt ℝ (fun q : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) p :=
          close3_embed24_contDiff.differentiable (by simp) p
        have hcomp : fderiv ℝ (chartAt Euc4 (Ψ_new (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∘
            fun q : Euc 2 => Ψ_new (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])) p =
            (fderiv ℝ (chartAt Euc4 (Ψ_new (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∘ Ψ_new)
              (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])).comp
            (fderiv ℝ (fun q : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) p) :=
          (hdiff1.hasFDerivAt.comp p hdiff2.hasFDerivAt).fderiv
        unfold IsManifoldImmersionAt
        rw [hcomp]
        have hinj2 : Function.Injective (fderiv ℝ (fun q : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) p) := by
          intro v₁ v₂ hEq
          have hlin : (fun q : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) =
              ((ContinuousLinearMap.mk
                ⟨⟨fun q : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0],
                  fun a b => by ext k; fin_cases k <;> simp⟩,
                 fun c a => by ext k; fin_cases k <;> simp⟩
                close3_embed24_contDiff.continuous) : Euc 2 →L[ℝ] Euc4) := rfl
          rw [hlin, ContinuousLinearMap.fderiv] at hEq
          ext i; fin_cases i
          · simpa using congrArg (fun x : Euc4 => x 1) hEq
          · simpa using congrArg (fun x : Euc4 => x 2) hEq
        exact hbij.1.comp hinj2
      core_self_transv := fun p hp q hq hne => by
        intro hEq
        dsimp only at hEq ⊢
        have hdp := hdp_sub_pt p hp q hq hne hEq
        have hpNB : p ∉ Metric.ball b_r r_u := by
          intro hpB
          have hqNB : q ∉ Metric.ball b_r r_u := fun hqB => by
            rw [hcore_in_all p hpB, hcore_in_all q hqB] at hEq
            exact hne (hrb0_inj (Metric.ball_subset_closedBall (Metric.ball_subset_ball hru_lt_b0.le hpB))
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball hru_lt_b0.le hqB)) (Ψ_q.injective hEq))
          rw [hcore_in_all p hpB, hcore_out q hq (fun h => hqNB (Metric.ball_subset_ball (half_le_self hru_pos.le) h))] at hEq
          exact hdisj_W_off p hpB q hq hqNB hEq
        have hqNB : q ∉ Metric.ball b_r r_u := by
          intro hqB
          rw [hcore_out p hp (fun h => hpNB (Metric.ball_subset_ball (half_le_self hru_pos.le) h)),
            hcore_in_all q hqB] at hEq
          exact hdisj_W_off q hqB p hp hpNB hEq.symm
        have hev_p : (fun u : Euc 2 => Ψ_new (WithLp.toLp 2 ![(0 : ℝ), u 0, u 1, 0])) =ᶠ[𝓝 p] W.wCore := by
          have hzp : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ Metric.thickening r_W' parabLens4D :=
            Metric.self_subset_thickening hrW'_pos parabLens4D ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩
          have hgt : 3 * r_u / 4 < ‖WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 1,
              (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 2] - b_r‖ := by
            have hge : r_u ≤ ‖p - b_r‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hpNB
            have heq' : WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 1,
                (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 2] = p := by ext i; fin_cases i <;> rfl
            rw [heq']; linarith
          exact (hΨnew_ev_out _ hzp hgt).comp_tendsto close3_embed24_contDiff.continuous.continuousAt
        have hev_q : (fun u : Euc 2 => Ψ_new (WithLp.toLp 2 ![(0 : ℝ), u 0, u 1, 0])) =ᶠ[𝓝 q] W.wCore := by
          have hzq : WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] ∈ Metric.thickening r_W' parabLens4D :=
            Metric.self_subset_thickening hrW'_pos parabLens4D ⟨rfl, rfl, hq.1, hq.2.1, hq.2.2⟩
          have hgt : 3 * r_u / 4 < ‖WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) 1,
              (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) 2] - b_r‖ := by
            have hge : r_u ≤ ‖q - b_r‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hqNB
            have heq' : WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) 1,
                (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) 2] = q := by ext i; fin_cases i <;> rfl
            rw [heq']; linarith
          exact (hΨnew_ev_out _ hzq hgt).comp_tendsto close3_embed24_contDiff.continuous.continuousAt
        have hpt : Ψ_new (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = W.wCore p := hev_p.eq_of_nhds
        rw [hpt]
        have hfd1 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hev_p.fun_comp (chartAt Euc4 (W.wCore p)))
        have hfd2 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hev_q.fun_comp (chartAt Euc4 (W.wCore p)))
        dsimp only at hfd1 hfd2
        have htr0 := W.core_self_transv p hp q hq hne hdp.1
        dsimp only at htr0 ⊢
        rw [hfd1, hfd2]
        exact htr0
      core_finite_dp := (W.core_finite_dp.subset Set.sdiff_subset).subset hdp_sub
      core_dp_int := fun p hp q hq hne hEq =>
        W.core_dp_int p hp q hq hne (hdp_sub_pt p hp q hq hne hEq).1
      core_outer_eq_collarTwist := fun p hp hnotIn => by
        have hp_notB : p ∉ Metric.ball b_r (r_u / 2) := fun h =>
          hnotIn (hrb0_inner (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) h)))
        rw [hcore_out p hp hp_notB]
        exact W.core_outer_eq_collarTwist p hp hnotIn
    }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨W', hW'm, hW'ε, hW'lam, hW'rW, hW'rtop, hW'Ψ⟩ := hW'_ex
  have hW'core : ∀ p : Euc 2, W'.wCore p = Ψ_new (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := fun p => by
    simp only [FramedWhitneyDiscOnCollar4D.wCore, hW'Ψ]
  have hW'_upos_eq : W'.wCore u_pos = Φ_col (parabSheetF q_pos) := by
    rw [hW'core, hcore_in_all u_pos (Metric.ball_subset_ball (half_le_self hru_pos.le) hupos_ball)]; exact hΨq_upos
  have hW'_uneg_eq : W'.wCore u_neg = Φ_col (parabSheetF q_neg) := by
    rw [hW'core, hcore_in_all u_neg (Metric.ball_subset_ball (half_le_self hru_pos.le) huneg_ball)]; exact hΨq_uneg
  have hW'_ev_ball : ∀ u ∈ Metric.ball b_r (r_u / 2), W'.wCore =ᶠ[𝓝 u] (Ψ_q ∘ W.wCore) := fun u hu => by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with x hx
    rw [hW'core]; exact hcore_in_all x (Metric.ball_subset_ball (half_le_self hru_pos.le) hx)
  have hW'_tr_pos : IsManifoldTransverseAt 4 W'.wCore (Φ_col ∘ parabSheetF) u_pos q_pos := by
    have hev := hW'_ev_ball u_pos hupos_ball
    unfold IsManifoldTransverseAt at hΨq_tr_pos ⊢
    intro hEq
    have hpt : W'.wCore u_pos = (Ψ_q ∘ W.wCore) u_pos := hev.eq_of_nhds
    rw [hpt] at hEq ⊢
    have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hev.fun_comp (chartAt Euc4 ((Ψ_q ∘ W.wCore) u_pos)))
    dsimp only at hΨq_tr_pos ⊢; rw [hfd]; exact hΨq_tr_pos hEq
  have hW'_tr_neg : IsManifoldTransverseAt 4 W'.wCore (Φ_col ∘ parabSheetF) u_neg q_neg := by
    have hev := hW'_ev_ball u_neg huneg_ball
    unfold IsManifoldTransverseAt at hΨq_tr_neg ⊢
    intro hEq
    have hpt : W'.wCore u_neg = (Ψ_q ∘ W.wCore) u_neg := hev.eq_of_nhds
    rw [hpt] at hEq ⊢
    have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hev.fun_comp (chartAt Euc4 ((Ψ_q ∘ W.wCore) u_neg)))
    dsimp only at hΨq_tr_neg ⊢; rw [hfd]; exact hΨq_tr_neg hEq
  have hball_int : Metric.ball b_r r_u ⊆ parabLensInt2D := fun p hp =>
    hrb0_int (Metric.ball_subset_closedBall (Metric.ball_subset_ball hru_lt_b0.le hp))
  have hball_disj_Z : Disjoint (Metric.ball b_r r_u) Z_W := Set.disjoint_left.mpr fun p hp hpZ => by
    by_cases hpb : p = b_r
    · exact hb_Z (hpb ▸ hpZ)
    · exact (hrb0_dpZ p (Metric.ball_subset_closedBall (Metric.ball_subset_ball hru_lt_b0.le hp)) hpb).2 hpZ
  have hdp_sub' : {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
      W'.wCore pq.1 = W'.wCore pq.2} ⊆
      {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
        W.wCore pq.1 = W.wCore pq.2} \ {(a_r, b_r), (b_r, a_r)} := by
    rintro ⟨p, q⟩ ⟨hp, hq, hne, hEq⟩
    rw [hW'core p, hW'core q] at hEq; exact hdp_sub (a := (p, q)) ⟨hp, hq, hne, hEq⟩
  have hdp_not_ball : ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q → W'.wCore p = W'.wCore q →
      p ∉ Metric.ball b_r r_u := by
    intro p hp q hq hne hEq hpB
    have hdp := hdp_sub' (a := (p, q)) ⟨hp, hq, hne, hEq⟩
    by_cases hpb : p = b_r
    · rw [hpb] at hne hdp
      have hqa : q ≠ a_r := fun h => hdp.2 (Or.inr (Prod.ext rfl h))
      exact hNoTriple b_r (parabLensInt2D_subset_parabLens2D hb_int) a_r (parabLensInt2D_subset_parabLens2D ha_int)
        q hq hab_ne.symm hne hqa.symm hab_eq.symm hdp.1.2.2.2
    · exact (hrb0_dpZ p (Metric.ball_subset_closedBall (Metric.ball_subset_ball hru_lt_b0.le hpB)) hpb).1
        ⟨(p, q), hdp.1, rfl⟩
  refine ⟨W', K_supp, r_u, u_pos, u_neg, q_pos, q_neg, hru_pos, hW'm, hW'ε, hW'lam,
    hW'rW.symm ▸ hrW'_le, hW'rtop.symm ▸ hrtop'_le_W,
    hball_int, hball_disj_Z,
    hKsupp_cpt, hKsupp_U, hKsupp_disj_avoid, hKsupp_sub_W,
    by rw [hW'Ψ, hW'rW]; exact hΨnew_img,
    fun p hp hnot => by rw [hW'core]; exact hcore_out p hp hnot,
    fun p hp => by
      rw [hW'core]
      by_cases hpB : p ∈ Metric.ball b_r r_u
      · rw [hcore_in_all p hpB]
        by_cases hK : W.wCore p ∈ K_supp
        · exact Or.inr (hKsupp_maps _ hK)
        · exact Or.inl (hΨq_out (W.wCore p) hK).1
      · exact Or.inl (hcore_out p hp (fun h => hpB (Metric.ball_subset_ball (half_le_self hru_pos.le) h))),
    fun p _ hpB => by
      rw [hW'core, hcore_in_all p hpB]
      by_cases hK : W.wCore p ∈ K_supp
      · exact Set.disjoint_left.mp hKsupp_disj_avoid (hKsupp_maps _ hK)
      · rw [(hΨq_out (W.wCore p) hK).1]
        exact hrb0_avoid p (Metric.ball_subset_closedBall (Metric.ball_subset_ball hru_lt_b0.le hpB)),
    hdp_not_ball,
    hdp_sub',
    fun p hp q₁ hq₁ q₂ hq₂ h12 h13 h23 hEq1 hEq2 =>
      hNoTriple p hp q₁ hq₁ q₂ hq₂ h12 h13 h23
        (hdp_sub' (a := (p, q₁)) ⟨hp, hq₁, h12, hEq1⟩).1.2.2.2
        (hdp_sub' (a := (p, q₂)) ⟨hp, hq₂, h13, hEq2⟩).1.2.2.2,
    hupos_ball, huneg_ball, hupos_ne,
    hqpos0, hqneg0,
    by rw [hW'rtop, hqpos1, abs_of_pos (mul_pos hσ_pos fingerRoot_pos)]; linarith [hrtop'_le_fr, mul_pos hσ_pos fingerRoot_pos],
    by rw [hqpos1, abs_of_pos (mul_pos hσ_pos fingerRoot_pos)]; nlinarith [h40σ_rtop, hfr_lt1, hσ_pos],
    by rw [hW'rtop, hqneg1, abs_neg, abs_of_pos (mul_pos hσ_pos fingerRoot_pos)]; linarith [hrtop'_le_fr, mul_pos hσ_pos fingerRoot_pos],
    by rw [hqneg1, abs_neg, abs_of_pos (mul_pos hσ_pos fingerRoot_pos)]; nlinarith [h40σ_rtop, hfr_lt1, hσ_pos],
    hqpos_ne, hW'_upos_eq, hW'_uneg_eq, hW'_tr_pos, hW'_tr_neg, ?_, ?_⟩
  · intro p hp q hq0 hq1 hFeq hInK
    rw [hW'core] at hFeq hInK
    by_cases hpB : p ∈ Metric.ball b_r r_u
    · rw [hcore_in_all p hpB] at hFeq hInK
      exact huniq_F_W p (Metric.ball_subset_closedBall hpB) q hq0 hq1 hFeq hInK
    · rw [hcore_out p (parabLensInt2D_subset_parabLens2D hp) (fun h => hpB (Metric.ball_subset_ball (half_le_self hru_pos.le) h))] at hFeq hInK
      exact False.elim (huniq_F_out p hp hpB q hq0 hq1 hFeq hInK)
  · intro p hp q hq0 hq1 hFeq
    rw [hW'rtop] at hq0 hq1
    rw [hW'core] at hFeq
    have hq0' : |q 0| ≤ 1 + W.r_top / 8 := hq0.trans (by linarith [hrtop'_le_W])
    have hq1' : |q 1| ≤ W.r_top / 8 := hq1.trans (by linarith [hrtop'_le_W])
    by_cases hpB : p ∈ Metric.ball b_r r_u
    · rw [hcore_in_all p hpB] at hFeq
      by_cases hInK : Ψ_q (W.wCore p) ∈ K_supp
      · rcases huniq_F_W p (Metric.ball_subset_closedBall hpB) q hq0' hq1' hFeq hInK with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rw [hqpos1, abs_of_pos (mul_pos hσ_pos fingerRoot_pos)] at hq1
          linarith [hrtop'_le_fr, mul_pos hσ_pos fingerRoot_pos]
        · rw [hqneg1, abs_neg, abs_of_pos (mul_pos hσ_pos fingerRoot_pos)] at hq1
          linarith [hrtop'_le_fr, mul_pos hσ_pos fingerRoot_pos]
      · have hnotK : W.wCore p ∉ K_supp := fun hK => hInK (hKsupp_maps _ hK)
        rw [(hΨq_out (W.wCore p) hnotK).1] at hFeq
        exact hF_disj_W p hp q hq0' hq1' hFeq
    · rw [hcore_out p (parabLensInt2D_subset_parabLens2D hp) (fun h => hpB (Metric.ball_subset_ball (half_le_self hru_pos.le) h))] at hFeq
      exact hF_disj_W p hp q hq0' hq1' hFeq

set_option maxHeartbeats 1600000 in
/-- **Master Embedded Framed Whitney Disc Producer (`close3_make_whitney_disc_embedded`)**:
Given ANY triple-point-free `W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col` (whose
self-double points all sit in `lensInnerMap W.ε '' ball 0 (1 - W.ε^2/8)` and avoid `Z_W`),
iteratively pushes every self-double point off `parabSheetF` via `close3_push_one_self_dp_to_lower`
and shrinks `r_W` via `exists_thickening_injOn_of_compact_injOn_immersion`, producing a literal
**EMBEDDED** `W_emb : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col` with:
1. `Set.InjOn W_emb.Ψ_W (Metric.thickening W_emb.r_W parabLens4D)` (a contractible embedded 4-ball!),
2. `W_emb.Ψ_W '' Metric.thickening W_emb.r_W parabLens4D ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D`,
3. Compact modification set `K_mod ⊆ U_nbhd ∩ W.Ψ_W '' thickening W.r_W parabLens4D`, disjoint from `K_avoid`
   (leaving ALL `𝒜`-caps, `parabSheetG`, `P_keep`, foreign `ℬ`-caps, and `K_fill` 100% untouched!),
4. Every intersection of `W_emb.wCore` with `Φ_col ∘ parabSheetF` (for `|q 0| ≤ 1 + W.r_top / 8,
   |q 1| ≤ W.r_top / 8`) inside `K_mod` is one of finitely many isolated transverse hits with
   `|q 0| < 1` and `W_emb.r_top / 8 < |q 1| < W.r_top / 16`! -/
theorem close3_make_whitney_disc_embedded
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    (hNoTriple : ∀ p ∈ parabLens2D, ∀ q₁ ∈ parabLens2D, ∀ q₂ ∈ parabLens2D,
      p ≠ q₁ → p ≠ q₂ → q₁ ≠ q₂ → W.wCore p = W.wCore q₁ → W.wCore p ≠ W.wCore q₂)
    (hdp_inner : ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q → W.wCore p = W.wCore q →
      p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8))
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite)
    (hdp_notZ : ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q → W.wCore p = W.wCore q → p ∉ Z_W)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → p ∉ Z_W → W.wCore p ∈ U_nbhd) :
    ∃ (W_emb : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col) (K_mod : Set M)
      (P_new : Set (Euc 2 × Euc 2)),
      W_emb.m = W.m ∧ W_emb.ε = W.ε ∧ W_emb.lam_box = W.lam_box ∧
      W_emb.r_W ≤ W.r_W ∧ W_emb.r_top ≤ W.r_top ∧
      Set.InjOn W_emb.Ψ_W (Metric.thickening W_emb.r_W parabLens4D) ∧
      IsCompact K_mod ∧ K_mod ⊆ U_nbhd ∧ Disjoint K_mod K_avoid ∧
      K_mod ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      W_emb.Ψ_W '' Metric.thickening W_emb.r_W parabLens4D ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ p ∈ parabLens2D, W_emb.wCore p = W.wCore p ∨
        (W_emb.wCore p ∈ K_mod ∧ W_emb.wCore p ∉ K_avoid)) ∧
      (∀ p ∈ parabLens2D, W.wCore p ∈ K_avoid → W_emb.wCore p = W.wCore p) ∧
      P_new.Finite ∧
      (∀ pq ∈ P_new, pq.1 ∈ parabLensInt2D ∧ pq.1 ∉ Z_W ∧
        |pq.2 0| < 1 ∧ W_emb.r_top / 8 < |pq.2 1| ∧ |pq.2 1| < W.r_top / 16 ∧
        W_emb.wCore pq.1 = Φ_col (parabSheetF pq.2) ∧
        IsManifoldTransverseAt 4 W_emb.wCore (Φ_col ∘ parabSheetF) pq.1 pq.2) ∧
      (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        W_emb.wCore p = Φ_col (parabSheetF q) → W_emb.wCore p ∈ K_mod → (p, q) ∈ P_new) ∧
      (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W_emb.r_top / 8 → |q 1| ≤ W_emb.r_top / 8 →
        W_emb.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W) := by
  classical
  -- Induction on `n ≥ dp(W).card` eliminating all self-double points one by one:
  have hind : ∀ n : ℕ, ∀ (Wt : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
      (Z_t : Set (Euc 2)) (P_t : Set (Euc 2 × Euc 2)) (K_t : Set M),
      Wt.m = W.m → Wt.ε = W.ε → Wt.lam_box = W.lam_box →
      Wt.r_W ≤ W.r_W → Wt.r_top ≤ W.r_top →
      Wt.core_finite_dp.toFinset.card ≤ n →
      (∀ p ∈ parabLens2D, ∀ q₁ ∈ parabLens2D, ∀ q₂ ∈ parabLens2D,
        p ≠ q₁ → p ≠ q₂ → q₁ ≠ q₂ → Wt.wCore p = Wt.wCore q₁ → Wt.wCore p ≠ Wt.wCore q₂) →
      (∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q → Wt.wCore p = Wt.wCore q →
        p ∈ lensInnerMap Wt.ε '' Metric.ball (0 : Euc 2) (1 - Wt.ε ^ 2 / 8)) →
      Z_t.Finite → Z_W ⊆ Z_t →
      (∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q → Wt.wCore p = Wt.wCore q → p ∉ Z_t) →
      (∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → Wt.wCore p ∈ K_avoid → p ∈ Z_t) →
      (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + Wt.r_top / 8 → |q 1| ≤ Wt.r_top / 8 →
        Wt.wCore p = Φ_col (parabSheetF q) → p ∈ Z_t) →
      (∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → p ∉ Z_t → Wt.wCore p ∈ U_nbhd) →
      IsCompact K_t → K_t ⊆ U_nbhd → Disjoint K_t K_avoid →
      K_t ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D →
      Wt.Ψ_W '' Metric.thickening Wt.r_W parabLens4D ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D →
      (∀ p ∈ parabLens2D, Wt.wCore p = W.wCore p ∨ (Wt.wCore p ∈ K_t ∧ Wt.wCore p ∉ K_avoid)) →
      (∀ p ∈ parabLens2D, W.wCore p ∈ K_avoid → Wt.wCore p = W.wCore p) →
      P_t.Finite →
      (∀ pq ∈ P_t, pq.1 ∈ parabLensInt2D ∧ pq.1 ∈ Z_t ∧ pq.1 ∉ Z_W ∧
        |pq.2 0| < 1 ∧ Wt.r_top / 8 < |pq.2 1| ∧ |pq.2 1| < W.r_top / 16 ∧
        Wt.wCore pq.1 = Φ_col (parabSheetF pq.2) ∧
        IsManifoldTransverseAt 4 Wt.wCore (Φ_col ∘ parabSheetF) pq.1 pq.2) →
      (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        Wt.wCore p = Φ_col (parabSheetF q) → Wt.wCore p ∈ K_t → (p, q) ∈ P_t) →
      (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + Wt.r_top / 8 → |q 1| ≤ Wt.r_top / 8 →
        Wt.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W) →
      ∃ (W_f : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col) (K_f : Set M) (P_f : Set (Euc 2 × Euc 2)),
        W_f.m = W.m ∧ W_f.ε = W.ε ∧ W_f.lam_box = W.lam_box ∧
        W_f.r_W ≤ W.r_W ∧ W_f.r_top ≤ W.r_top ∧
        Set.InjOn W_f.wCore parabLens2D ∧
        IsCompact K_f ∧ K_f ⊆ U_nbhd ∧ Disjoint K_f K_avoid ∧
        K_f ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
        W_f.Ψ_W '' Metric.thickening W_f.r_W parabLens4D ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
        (∀ p ∈ parabLens2D, W_f.wCore p = W.wCore p ∨ (W_f.wCore p ∈ K_f ∧ W_f.wCore p ∉ K_avoid)) ∧
        (∀ p ∈ parabLens2D, W.wCore p ∈ K_avoid → W_f.wCore p = W.wCore p) ∧
        P_f.Finite ∧
        (∀ pq ∈ P_f, pq.1 ∈ parabLensInt2D ∧ pq.1 ∉ Z_W ∧
          |pq.2 0| < 1 ∧ W_f.r_top / 8 < |pq.2 1| ∧ |pq.2 1| < W.r_top / 16 ∧
          W_f.wCore pq.1 = Φ_col (parabSheetF pq.2) ∧
          IsManifoldTransverseAt 4 W_f.wCore (Φ_col ∘ parabSheetF) pq.1 pq.2) ∧
        (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
          W_f.wCore p = Φ_col (parabSheetF q) → W_f.wCore p ∈ K_f → (p, q) ∈ P_f) ∧
        (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W_f.r_top / 8 → |q 1| ≤ W_f.r_top / 8 →
          W_f.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W) := by
    intro n
    induction n with
    | zero =>
      intro Wt Z_t P_t K_t hm hε hlam hrW hrtop hcard _ _ _ _ _ _ _ _ hKt hKU hKA hKW hImg hOr hKeep hPf hPprop hPin hFZW
      have hemp : Wt.core_finite_dp.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hinj : Set.InjOn Wt.wCore parabLens2D := by
        intro p hp q hq hEq
        by_contra hne
        have hmem : (p, q) ∈ Wt.core_finite_dp.toFinset :=
          Wt.core_finite_dp.mem_toFinset.mpr ⟨hp, hq, hne, hEq⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      exact ⟨Wt, K_t, P_t, hm, hε, hlam, hrW, hrtop, hinj, hKt, hKU, hKA, hKW, hImg, hOr, hKeep,
        hPf, fun pq hpq => let h := hPprop pq hpq; ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
        hPin, hFZW⟩
    | succ n ih =>
      intro Wt Z_t P_t K_t hm hε hlam hrW hrtop hcard hNoTr hInner hZt_fin hZW_sub hdpZ hKA_W hF_W hU_W
        hKt hKU hKA hKW hImg hOr hKeep hPf hPprop hPin hFZW
      by_cases hemp : Wt.core_finite_dp.toFinset = ∅
      · have hinj : Set.InjOn Wt.wCore parabLens2D := by
          intro p hp q hq hEq; by_contra hne
          have hmem : (p, q) ∈ Wt.core_finite_dp.toFinset := Wt.core_finite_dp.mem_toFinset.mpr ⟨hp, hq, hne, hEq⟩
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        exact ⟨Wt, K_t, P_t, hm, hε, hlam, hrW, hrtop, hinj, hKt, hKU, hKA, hKW, hImg, hOr, hKeep,
          hPf, fun pq hpq => let h := hPprop pq hpq; ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
          hPin, hFZW⟩
      · obtain ⟨⟨a_r, b_r⟩, hab_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hab_dp := Wt.core_finite_dp.mem_toFinset.mp hab_mem
        obtain ⟨ha_int, hb_int⟩ := Wt.core_dp_int a_r hab_dp.1 b_r hab_dp.2.1 hab_dp.2.2.1 hab_dp.2.2.2
        have hb_inner := hInner b_r hab_dp.2.1 a_r hab_dp.1 hab_dp.2.2.1.symm hab_dp.2.2.2.symm
        have ha_nZ := hdpZ a_r hab_dp.1 b_r hab_dp.2.1 hab_dp.2.2.1 hab_dp.2.2.2
        have hb_nZ := hdpZ b_r hab_dp.2.1 a_r hab_dp.1 hab_dp.2.2.1.symm hab_dp.2.2.2.symm
        -- Also protect `K_avoid ∪ P_pts ∪ F_band` so old `P_t` hits and the `Wt.r_top .. W.r_top` collar band are untouched!
        let P_pts : Set M := (fun pq : Euc 2 × Euc 2 => Wt.wCore pq.1) '' P_t
        have hPpts_cl : IsClosed P_pts := (hPf.image _).isClosed
        have hF_in_th0 : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
            parabSheetF q ∈ Metric.thickening W.r_top parabLensBdry4D := fun q hq0 hq1 => by
          let s_cl : ℝ := max (-1) (min 1 (q 0))
          have hscl_abs : |s_cl| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
          have hscl_diff : |q 0 - s_cl| ≤ W.r_top / 8 := by
            rcases abs_le.mp hq0 with ⟨hlo, hhi⟩
            by_cases h1 : q 0 ≤ -1
            · have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
              rw [this, abs_of_nonpos (by linarith)]; linarith
            · by_cases h2 : 1 ≤ q 0
              · have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
                rw [this, abs_of_nonneg (by linarith)]; linarith
              · push Not at h1 h2
                have : s_cl = q 0 := by dsimp [s_cl]; rw [min_eq_right h2.le, max_eq_right h1.le]
                rw [this, sub_self, abs_zero]; linarith [W.hrtop_pos]
          refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0],
            ⟨rfl, rfl, hscl_abs, Or.inl rfl⟩, ?_⟩
          rw [dist_eq_norm]
          have hsq : ‖parabSheetF q - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]‖ ^ 2 =
              (q 0 - s_cl) ^ 2 + (q 0 ^ 2 - s_cl ^ 2) ^ 2 + q 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [parabSheetF, Real.norm_eq_abs, sq_abs]
          have hsum_le : |q 0 + s_cl| ≤ 3 := by
            have : W.r_top < 1 := by linarith [W.hrtop_lt, W.hlam_lt]
            exact (abs_add_le (q 0) s_cl).trans (by linarith [hq0, hscl_abs])
          have hsq_diff : |q 0 ^ 2 - s_cl ^ 2| ≤ 3 * (W.r_top / 8) := by
            rw [show q 0 ^ 2 - s_cl ^ 2 = (q 0 + s_cl) * (q 0 - s_cl) by ring, abs_mul]
            exact mul_le_mul hsum_le hscl_diff (abs_nonneg _) (by norm_num)
          have h1 : (q 0 - s_cl) ^ 2 ≤ (W.r_top / 8) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0 - s_cl), W.hrtop_pos]) hscl_diff
          have h2 : (q 0 ^ 2 - s_cl ^ 2) ^ 2 ≤ (3 * (W.r_top / 8)) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0 ^ 2 - s_cl ^ 2), W.hrtop_pos]) hsq_diff
          have h3 : q 1 ^ 2 ≤ (W.r_top / 8) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1), W.hrtop_pos]) hq1
          nlinarith [norm_nonneg (parabSheetF q - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]), W.hrtop_pos]
        have hbdry_sub_lens0 : parabLensBdry4D ⊆ parabLens4D := fun x hx =>
          ⟨hx.1, hx.2.1, hx.2.2.1,
            hx.2.2.2.elim (fun h => h.symm.le) (fun h => by rw [h]; nlinarith [sq_abs (x 1), abs_nonneg (x 1), hx.2.2.1]),
            hx.2.2.2.elim (fun h => by rw [h]; nlinarith [sq_abs (x 1), abs_nonneg (x 1), hx.2.2.1]) (fun h => h.le)⟩
        have hF_eq_Ψ0 : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
            Φ_col (parabSheetF q) = W.Ψ_W (parabSheetF q) := fun q hq0 hq1 => by
          rw [W.eq_topTwist_near_bdry _ (hF_in_th0 q hq0 hq1)]
          congr 1; have hq_eq : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
          rw [hq_eq]; exact (topTwistDiffeo_fixes_parabSheetF W.m (q 0) (q 1)).symm
        let K_Fband : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + W.r_top / 8 ∧ |q 1| ≤ W.r_top / 8 ∧
          (1 + Wt.r_top / 8 ≤ |q 0| ∨ Wt.r_top / 8 ≤ |q 1|)}
        have hKFband_cpt : IsCompact K_Fband := by
          refine (isCompact_closedBall (0 : Euc 2) (2 + W.r_top)).of_isClosed_subset
            ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
              ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const).inter
                ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).union
                  (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs))))
            (fun q hq => by
              rw [mem_closedBall_zero_iff]
              have hsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
              have h0 : q 0 ^ 2 ≤ (1 + W.r_top / 8) ^ 2 := by
                rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0), W.hrtop_pos]) hq.1
              have h1 : q 1 ^ 2 ≤ (W.r_top / 8) ^ 2 := by
                rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1), W.hrtop_pos]) hq.2.1
              nlinarith [norm_nonneg q, W.hrtop_pos])
        let F_band : Set M := (Φ_col ∘ parabSheetF) '' K_Fband
        have hFband_cl : IsClosed F_band := by
          have hcont : ContinuousOn (Φ_col ∘ parabSheetF) K_Fband :=
            (W.contMDiffOn_Ψ.continuousOn.comp parabSheetF_contDiff.continuous.continuousOn
              fun q hq => Metric.thickening_mono W.hrtop_le _
                (Metric.thickening_subset_of_subset W.r_top hbdry_sub_lens0 (hF_in_th0 q hq.1 hq.2.1))).congr
              fun q hq => hF_eq_Ψ0 q hq.1 hq.2.1
          exact (hKFband_cpt.image_of_continuousOn hcont).isClosed
        let K_av1 : Set M := (K_avoid ∪ P_pts) ∪ F_band
        have hKav1_cl : IsClosed K_av1 := (hK_cl.union hPpts_cl).union hFband_cl
        have hKav1_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → Wt.wCore p ∈ K_av1 → p ∈ Z_t := by
          intro p hp hlt hmem
          rcases hmem with (h1 | ⟨pq, hpq, hEq⟩) | ⟨q, hq, hEq⟩
          · exact hKA_W p hp hlt h1
          · by_cases hpe : p = pq.1
            · rw [hpe]; exact (hPprop pq hpq).2.1
            · exfalso
              have hq1_int := (hPprop pq hpq).1
              exact hdpZ pq.1 (parabLensInt2D_subset_parabLens2D hq1_int) p hp (Ne.symm hpe) hEq (hPprop pq hpq).2.1
          · by_cases hp_int : p ∈ parabLensInt2D
            · rcases hOr p hp with hW_eq | ⟨hInKt, _⟩
              · exact hZW_sub (hF_disj_W p hp_int q hq.1 hq.2.1 (hW_eq.symm.trans hEq.symm))
              · exact (hPprop (p, q) (hPin p hp_int q hq.1 hq.2.1 hEq.symm hInKt)).2.1
            · exfalso
              have hp0_sq : p 0 ^ 2 < 1 := by linarith [hp.2.1, hlt]
              have hp0_abs : |p 0| < 1 := by nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
              have hp1_eq : p 1 = p 0 ^ 2 - 1 := by
                by_contra hne
                exact hp_int ⟨hp0_abs, lt_of_le_of_ne hp.2.1 (Ne.symm hne), hlt⟩
              have hp_bdry : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] = parabSheetF (WithLp.toLp 2 ![p 0, 0]) := by
                ext k; fin_cases k <;> simp [parabSheetF, hp1_eq]
              have hWt_p : Wt.wCore p = Φ_col (parabSheetF (WithLp.toLp 2 ![p 0, 0])) := by
                change Wt.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = _
                rw [hp_bdry, Wt.eq_topTwist_near_bdry _
                  (Metric.self_subset_thickening Wt.hrtop_pos parabLensBdry4D
                    ⟨by simp [parabSheetF], by simp [parabSheetF], hp0_abs.le, Or.inl (by simp [parabSheetF])⟩),
                  topTwistDiffeo_fixes_parabSheetF]
              have hWrt_lt_ρc : W.r_top ≤ ρ_c :=
                W.hrtop_le.trans (W.hrW_lt.le.trans (by linarith [hρc0]))
              have hpar_eq : parabSheetF (WithLp.toLp 2 ![p 0, 0]) = parabSheetF q :=
                hΦ_inj (Metric.self_subset_thickening hρc0 parabLensBdry4D
                    ⟨by simp [parabSheetF], by simp [parabSheetF], hp0_abs.le, Or.inl (by simp [parabSheetF])⟩)
                  (Metric.thickening_mono hWrt_lt_ρc parabLensBdry4D (hF_in_th0 q hq.1 hq.2.1))
                  (hWt_p.symm.trans hEq.symm)
              have hq0_eq : q 0 = p 0 := by
                have := congrArg (fun x : Euc4 => x 1) hpar_eq
                simpa [parabSheetF] using this.symm
              have hq1_eq : q 1 = 0 := by
                have := congrArg (fun x : Euc4 => x 3) hpar_eq
                simpa [parabSheetF] using this.symm
              rcases hq.2.2 with hlo | hhi
              · rw [hq0_eq] at hlo; linarith [hp0_abs, Wt.hrtop_pos]
              · rw [hq1_eq, abs_zero] at hhi; linarith [Wt.hrtop_pos]
        obtain ⟨W1, K_supp, r_u, u_pos, u_neg, q_pos, q_neg, hru0, hm1, hε1, hlam1, hrW1, hrtop1,
          hball_int, hball_disj_Zt,
          hKs_cpt, hKs_U, hKs_disj, hKs_W, hImg1, hOut1, hOr1, hInNotAv, hdp1_notB, hdp1_sub, hNoTr1,
          hupos_b, huneg_b, hupos_ne, hqp0, hqn0, hqp1_lo, hqp1_hi, hqn1_lo, hqn1_hi, hqpos_ne,
          hW1_pos, hW1_neg, htr1_pos, htr1_neg, hUniq1, hF1_Zt⟩ :=
          close3_push_one_self_dp_to_lower Wt hρc0 hρc1 hΦ_inj orient ha_int hb_int hab_dp.2.2.1 hab_dp.2.2.2
            hNoTr hb_inner hZt_fin ha_nZ hb_nZ hKav1_cl hKav1_W hF_W hU_open hU_W
        have hcard1 : W1.core_finite_dp.toFinset.card ≤ n := by
          have hsub_fs : W1.core_finite_dp.toFinset ⊆ Wt.core_finite_dp.toFinset.erase (a_r, b_r) := by
            intro pq hpq
            have h1 := hdp1_sub (W1.core_finite_dp.mem_toFinset.mp hpq)
            exact Finset.mem_erase.mpr ⟨fun h => h1.2 (Or.inl h), Wt.core_finite_dp.mem_toFinset.mpr h1.1⟩
          have hlt := (Finset.card_le_card hsub_fs).trans_lt (Finset.card_erase_lt_of_mem hab_mem)
          omega
        let Z_1 : Set (Euc 2) := Z_t ∪ {u_pos, u_neg}
        let P_1 : Set (Euc 2 × Euc 2) := P_t ∪ {(u_pos, q_pos), (u_neg, q_neg)}
        let K_1 : Set M := K_t ∪ K_supp
        have hKs_disj_KA : Disjoint K_supp K_avoid :=
          hKs_disj.mono_right (subset_union_left.trans subset_union_left)
        have hKs_disj_Fband : Disjoint K_supp F_band :=
          hKs_disj.mono_right subset_union_right
        have hupos_ball : u_pos ∈ Metric.ball b_r r_u :=
          Metric.ball_subset_ball (half_le_self hru0.le) hupos_b
        have huneg_ball : u_neg ∈ Metric.ball b_r r_u :=
          Metric.ball_subset_ball (half_le_self hru0.le) huneg_b
        refine ih W1 Z_1 P_1 K_1 (hm1.trans hm) (hε1.trans hε) (hlam1.trans hlam)
          (hrW1.trans hrW) (hrtop1.trans hrtop) hcard1 hNoTr1
          (fun p hp q hq hne hEq => hε1.symm ▸ hInner p hp q hq hne (hdp1_sub (a := (p, q)) ⟨hp, hq, hne, hEq⟩).1.2.2.2)
          (hZt_fin.union ((Set.finite_singleton u_neg).insert u_pos))
          (hZW_sub.trans subset_union_left)
          (fun p hp q hq hne hEq hpZ1 => by
            rcases hpZ1 with hpZt | (rfl | rfl)
            · exact hdpZ p hp q hq hne (hdp1_sub (a := (p, q)) ⟨hp, hq, hne, hEq⟩).1.2.2.2 hpZt
            · exact hdp1_notB p hp q hq hne hEq hupos_ball
            · exact hdp1_notB p hp q hq hne hEq huneg_ball)
          (fun p hp hlt hKA_p => by
            by_cases hpB : p ∈ Metric.ball b_r r_u
            · exact False.elim (hInNotAv p hp hpB (Or.inl (Or.inl hKA_p)))
            · have hEq_out := hOut1 p hp (fun h => hpB (Metric.ball_subset_ball (half_le_self hru0.le) h))
              exact Or.inl (hKA_W p hp hlt (hEq_out ▸ hKA_p)))
          (fun p hp q hq0 hq1 hEq => Or.inl (hF1_Zt p hp q hq0 hq1 hEq))
          (fun p hp hlt hpNZ1 => by
            rcases hOr1 p hp with hEq | hKs
            · rw [hEq]; exact hU_W p hp hlt (fun h => hpNZ1 (Or.inl h))
            · exact hKs_U hKs)
          (hKt.union hKs_cpt) (Set.union_subset hKU hKs_U) (hKA.union_left hKs_disj_KA)
          (Set.union_subset hKW (hKs_W.trans hImg)) (hImg1.trans hImg)
          (fun p hp => by
            rcases hOr1 p hp with hEq | hKs
            · rw [hEq]
              rcases hOr p hp with hEqW | ⟨hInKt, hNA⟩
              · exact Or.inl hEqW
              · exact Or.inr ⟨Or.inl hInKt, hNA⟩
            · exact Or.inr ⟨Or.inr hKs, Set.disjoint_left.mp hKs_disj_KA hKs⟩)
          (fun p hp hKA_p => by
            have hWt_p := hKeep p hp hKA_p
            have hpNB : p ∉ Metric.ball b_r r_u := fun hpB => by
              have hp_int := hball_int hpB
              exact Set.disjoint_left.mp hball_disj_Zt hpB (hKA_W p hp hp_int.2.2 (hWt_p.symm ▸ hKA_p))
            rw [hOut1 p hp (fun h => hpNB (Metric.ball_subset_ball (half_le_self hru0.le) h)), hWt_p])
          (hPf.union ((Set.finite_singleton _).insert _))
          (fun pq hpq => by
            rcases hpq with hpq_t | (rfl | rfl)
            · have hP := hPprop pq hpq_t
              have hpNB : pq.1 ∉ Metric.ball b_r r_u := fun h => Set.disjoint_left.mp hball_disj_Zt h hP.2.1
              have hev : W1.wCore =ᶠ[𝓝 pq.1] Wt.wCore := by
                have hopen : IsOpen (Metric.ball pq.1 (r_u / 2) ∩ parabLensInt2D) :=
                  Metric.isOpen_ball.inter isOpen_parabLensInt2D
                filter_upwards [hopen.mem_nhds ⟨Metric.mem_ball_self (half_pos hru0), hP.1⟩] with x hx
                have hxNB : x ∉ Metric.ball b_r (r_u / 2) := fun hxB => by
                  have h1 : dist pq.1 b_r < r_u :=
                    (dist_triangle pq.1 x b_r).trans_lt (by
                      have ha : dist pq.1 x < r_u / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hx.1
                      have hb : dist x b_r < r_u / 2 := Metric.mem_ball.mp hxB
                      linarith)
                  exact hpNB (Metric.mem_ball.mpr h1)
                exact hOut1 x (parabLensInt2D_subset_parabLens2D hx.2) hxNB
              have hEq_pt : W1.wCore pq.1 = Wt.wCore pq.1 := hev.eq_of_nhds
              refine ⟨hP.1, Or.inl hP.2.1, hP.2.2.1, hP.2.2.2.1,
                lt_of_le_of_lt (by linarith [hrtop1]) hP.2.2.2.2.1, hP.2.2.2.2.2.1,
                hEq_pt.trans hP.2.2.2.2.2.2.1, ?_⟩
              have htr0 := hP.2.2.2.2.2.2.2
              unfold IsManifoldTransverseAt at htr0 ⊢
              intro hEq
              rw [hEq_pt] at hEq ⊢
              have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hev.fun_comp (chartAt Euc4 (Wt.wCore pq.1)))
              dsimp only
              rw [hfd]; exact htr0 hEq
            · exact ⟨hball_int hupos_ball, Or.inr (Or.inl rfl),
                fun h => Set.disjoint_left.mp hball_disj_Zt hupos_ball (hZW_sub h),
                hqp0, hqp1_lo, lt_of_lt_of_le hqp1_hi (by linarith [hrtop]), hW1_pos, htr1_pos⟩
            · exact ⟨hball_int huneg_ball, Or.inr (Or.inr rfl),
                fun h => Set.disjoint_left.mp hball_disj_Zt huneg_ball (hZW_sub h),
                hqn0, hqn1_lo, lt_of_lt_of_le hqn1_hi (by linarith [hrtop]), hW1_neg, htr1_neg⟩)
          (fun p hp q hq0 hq1 hEq hInK1 => by
            by_cases hInKs : W1.wCore p ∈ K_supp
            · have hq_in_Wt : |q 0| ≤ 1 + Wt.r_top / 8 ∧ |q 1| ≤ Wt.r_top / 8 := by
                by_contra hnot
                push Not at hnot
                have hband : q ∈ K_Fband := by
                  refine ⟨hq0, hq1, ?_⟩
                  by_cases h0 : |q 0| ≤ 1 + Wt.r_top / 8
                  · exact Or.inr (hnot h0).le
                  · exact Or.inl (lt_of_not_ge h0).le
                exact Set.disjoint_left.mp hKs_disj_Fband hInKs ⟨q, hband, hEq.symm⟩
              rcases hUniq1 p hp q hq_in_Wt.1 hq_in_Wt.2 hEq hInKs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · have hInKt : W1.wCore p ∈ K_t := hInK1.resolve_right hInKs
              have hEq_Wt : W1.wCore p = Wt.wCore p :=
                (hOr1 p (parabLensInt2D_subset_parabLens2D hp)).resolve_right hInKs
              exact Or.inl (hPin p hp q hq0 hq1 (hEq_Wt.symm.trans hEq) (hEq_Wt ▸ hInKt)))
          (fun p hp q hq0 hq1 hEq => by
            have hpZt : p ∈ Z_t := hF1_Zt p hp q hq0 hq1 hEq
            have hpNB : p ∉ Metric.ball b_r r_u := fun h => Set.disjoint_left.mp hball_disj_Zt h hpZt
            have hEq_Wt : W1.wCore p = Wt.wCore p :=
              hOut1 p (parabLensInt2D_subset_parabLens2D hp) (fun h => hpNB (Metric.ball_subset_ball (half_le_self hru0.le) h))
            exact hFZW p hp q (hq0.trans (by linarith [hrtop1])) (hq1.trans (by linarith [hrtop1])) (hEq_Wt.symm.trans hEq))
  -- Initialize the induction at `W`, `Z_W`, `∅`, `∅`:
  obtain ⟨W_f, K_f, P_f, hm_f, hε_f, hlam_f, hrW_f, hrtop_f, hinj_core,
    hKf_cpt, hKf_U, hKf_KA, hKf_W, hImg_f, hOr_f, hKeep_f, hPf_fin, hPf_prop, hPf_in, hFZW_f⟩ :=
    hind W.core_finite_dp.toFinset.card W Z_W ∅ ∅ rfl rfl rfl le_rfl le_rfl le_rfl
      hNoTriple hdp_inner hZ_fin Subset.rfl hdp_notZ hK_disj_W hF_disj_W hU_cov_W
      isCompact_empty (Set.empty_subset _) (Set.empty_disjoint _) (Set.empty_subset _)
      Subset.rfl (fun _ _ => Or.inl rfl) (fun _ _ _ => rfl)
      Set.finite_empty (fun _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) hF_disj_W
  -- Shrink `r_W` via `exists_thickening_injOn_of_compact_injOn_immersion` to make `W_emb.Ψ_W` injective on `thickening W_emb.r_W parabLens4D`!
  have hWf_inj_lens : Set.InjOn W_f.Ψ_W parabLens4D := by
    intro x hx y hy hEq
    have hx_eq : x = WithLp.toLp 2 ![(0 : ℝ), x 1, x 2, 0] := by ext k; fin_cases k <;> simp [hx.1, hx.2.1]
    have hy_eq : y = WithLp.toLp 2 ![(0 : ℝ), y 1, y 2, 0] := by ext k; fin_cases k <;> simp [hy.1, hy.2.1]
    have hpx : WithLp.toLp 2 ![x 1, x 2] ∈ parabLens2D := ⟨hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
    have hpy : WithLp.toLp 2 ![y 1, y 2] ∈ parabLens2D := ⟨hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2⟩
    have hcore_eq : W_f.wCore (WithLp.toLp 2 ![x 1, x 2]) = W_f.wCore (WithLp.toLp 2 ![y 1, y 2]) := by
      change W_f.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), x 1, x 2, 0]) = W_f.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), y 1, y 2, 0])
      rw [← hx_eq, ← hy_eq]; exact hEq
    have hp_eq := hinj_core hpx hpy hcore_eq
    rw [hx_eq, hy_eq]
    have h1 : x 1 = y 1 := by simpa using congrArg (fun v : Euc 2 => v 0) hp_eq
    have h2 : x 2 = y 2 := by simpa using congrArg (fun v : Euc 2 => v 1) hp_eq
    rw [h1, h2]
  obtain ⟨ρ_emb, hρemb_pos, hρemb_sub, hρemb_inj⟩ :=
    exists_thickening_injOn_of_compact_injOn_immersion Metric.isOpen_thickening isCompact_parabLens4D
      (Metric.self_subset_thickening W_f.hrW_pos parabLens4D)
      W_f.contMDiffOn_Ψ W_f.bij_fderiv_Ψ hWf_inj_lens
  let r_W_emb : ℝ := min W_f.r_W ρ_emb
  let r_top_emb : ℝ := min W_f.r_top r_W_emb
  have hrWe_pos : 0 < r_W_emb := lt_min W_f.hrW_pos hρemb_pos
  have hrWe_le_f : r_W_emb ≤ W_f.r_W := min_le_left _ _
  have hrWe_le_ρ : r_W_emb ≤ ρ_emb := min_le_right _ _
  have hrte_pos : 0 < r_top_emb := lt_min W_f.hrtop_pos hrWe_pos
  have hrte_le_f : r_top_emb ≤ W_f.r_top := min_le_left _ _
  have hrte_le_W : r_top_emb ≤ r_W_emb := min_le_right _ _
  have hth_sub_f : Metric.thickening r_W_emb parabLens4D ⊆ Metric.thickening W_f.r_W parabLens4D :=
    Metric.thickening_mono hrWe_le_f parabLens4D
  have hth_sub_ρ : Metric.thickening r_W_emb parabLens4D ⊆ Metric.thickening ρ_emb parabLens4D :=
    Metric.thickening_mono hrWe_le_ρ parabLens4D
  let W_emb : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col := {
    m := W_f.m
    ε := W_f.ε
    lam_box := W_f.lam_box
    r_W := r_W_emb
    r_top := r_top_emb
    hε_pos := W_f.hε_pos
    hε_le := W_f.hε_le
    hlam_pos := W_f.hlam_pos
    hlam_lt := W_f.hlam_lt
    hrW_pos := hrWe_pos
    hrW_lt := lt_of_le_of_lt hrWe_le_f W_f.hrW_lt
    hrtop_pos := hrte_pos
    hrtop_le := hrte_le_W
    hrtop_lt := lt_of_le_of_lt hrte_le_f W_f.hrtop_lt
    Ψ_W := W_f.Ψ_W
    contMDiffOn_Ψ := W_f.contMDiffOn_Ψ.mono hth_sub_f
    bij_fderiv_Ψ := fun z hz => W_f.bij_fderiv_Ψ z (hth_sub_f hz)
    eq_topTwist_near_bdry := fun z hz =>
      W_f.eq_topTwist_near_bdry z (Metric.thickening_mono hrte_le_f parabLensBdry4D hz)
    eq_parabSheetF := fun s t hs ht =>
      W_f.eq_parabSheetF s t (hs.trans (by linarith [hrte_le_f])) (lt_of_lt_of_le ht (by linarith [hrte_le_f]))
    eq_parabSheetG := fun t s hs ht =>
      W_f.eq_parabSheetG t s (hs.trans (by linarith [hrte_le_f])) (lt_of_lt_of_le ht (by linarith [hrte_le_f]))
    disj_K := W_f.disj_K.mono_left (Set.image_mono hth_sub_f)
    small := W_f.small.mono (Set.image_mono hth_sub_f)
    core_imm := W_f.core_imm
    core_self_transv := W_f.core_self_transv
    core_finite_dp := W_f.core_finite_dp
    core_dp_int := W_f.core_dp_int
    core_outer_eq_collarTwist := W_f.core_outer_eq_collarTwist
  }
  refine ⟨W_emb, K_f, P_f, hm_f, hε_f, hlam_f, hrWe_le_f.trans hrW_f, hrte_le_f.trans hrtop_f,
    hρemb_inj.mono hth_sub_ρ, hKf_cpt, hKf_U, hKf_KA, hKf_W,
    (Set.image_mono hth_sub_f).trans hImg_f,
    hOr_f, hKeep_f, hPf_fin,
    fun pq hpq => let h := hPf_prop pq hpq;
      ⟨h.1, h.2.1, h.2.2.1, lt_of_le_of_lt (by linarith [hrte_le_f]) h.2.2.2.1,
        h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
    hPf_in,
    fun p hp q hq0 hq1 hEq =>
      hFZW_f p hp q (hq0.trans (by linarith [hrte_le_f])) (hq1.trans (by linarith [hrte_le_f])) hEq⟩

end EmbedWhitneyDisc

#print axioms close3_fill_loop_in_embedded_thickening
#print axioms close3_fill_whitneySegLoop_of_homotopy
#print axioms close3_fill_whitneySegLoop_in_patch_and_ball
#print axioms close3_fill_whitneySegLoop_self_in_patch
#print axioms close3_push_one_self_dp_to_lower
#print axioms close3_make_whitney_disc_embedded

end Poincare4DModern.Core
