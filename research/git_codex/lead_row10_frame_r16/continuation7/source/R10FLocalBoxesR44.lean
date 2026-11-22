import R10FSubStageConnR44

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Metric Topology TopologicalSpace Function
open scoped Manifold ContinuousMap

namespace Poincare4D.R10F.R44

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 ActualFrontier
open CassonDesignRealization.ArbitraryTree
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ParentCollarLead.PCE (Half3 halfCoordinates)

/-- In `Half3 = ℝ³ × [0, ∞)`, a product neighborhood of any point has its positive-height
part preconnected and dense in the whole neighborhood. -/
theorem half3_box_pos_preconnected_dense (a : Half3) {δ : ℝ} (hδ : 0 < δ) :
    let B : Set Half3 := ball a.1 δ ×ˢ {t : Ici (0 : ℝ) | |t.val - a.2.val| < δ}
    let P : Set Half3 := ball a.1 δ ×ˢ {t : Ici (0 : ℝ) | 0 < t.val ∧ |t.val - a.2.val| < δ}
    IsOpen B ∧ a ∈ B ∧ IsPreconnected P ∧ B ⊆ closure P := by
  intro B P
  have hBopen : IsOpen B :=
    isOpen_ball.prod (isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const)
  have haB : a ∈ B := ⟨mem_ball_self hδ, by simp [hδ]⟩
  have hP_pre : IsPreconnected P := by
    have hI : IsPreconnected ({t : Ici (0 : ℝ) | 0 < t.val ∧ |t.val - a.2.val| < δ}) := by
      have hconv : IsPreconnected (Ioo (max 0 (a.2.val - δ)) (a.2.val + δ)) :=
        (convex_Ioo _ _).isPreconnected
      have heq : (Subtype.val : Ici (0 : ℝ) → ℝ) ''
          {t : Ici (0 : ℝ) | 0 < t.val ∧ |t.val - a.2.val| < δ} =
          Ioo (max 0 (a.2.val - δ)) (a.2.val + δ) := by
        ext r
        constructor
        · rintro ⟨t, ⟨ht0, htd⟩, rfl⟩
          rw [abs_lt] at htd
          exact ⟨max_lt ht0 (by linarith), by linarith⟩
        · rintro ⟨h1, h2⟩
          have hr0 : 0 < r := (le_max_left _ _).trans_lt h1
          have hr1 : a.2.val - δ < r := (le_max_right _ _).trans_lt h1
          exact ⟨⟨r, hr0.le⟩, ⟨hr0, abs_lt.mpr ⟨by linarith, by linarith⟩⟩, rfl⟩
      rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image, heq]
      exact hconv
    exact (convex_ball a.1 δ).isPreconnected.prod hI
  have hB_dense : B ⊆ closure P := by
    rintro ⟨u, ⟨t, ht0⟩⟩ ⟨hu, ht⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases htp : 0 < t
    · exact ⟨(u, ⟨t, ht0⟩), ⟨hu, htp, ht⟩, by simpa using hε⟩
    · have ht_zero : t = 0 := le_antisymm (le_of_not_gt htp) ht0
      subst ht_zero
      have ha_lt : a.2.val < δ := by
        change |0 - a.2.val| < δ at ht
        have := (abs_lt.mp ht).1
        linarith
      let s := min (ε / 2) ((δ - a.2.val) / 2)
      have hs_pos : 0 < s := lt_min (half_pos hε) (half_pos (by linarith))
      have hs_lt_e : s < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      have hs_lt_d : |s - a.2.val| < δ := by
        rw [abs_lt]
        have hs1 : s ≤ (δ - a.2.val) / 2 := min_le_right _ _
        have ha0 : 0 ≤ a.2.val := a.2.property
        constructor <;> linarith
      refine ⟨(u, ⟨s, hs_pos.le⟩), ⟨hu, hs_pos, hs_lt_d⟩, ?_⟩
      change max (dist u u) (dist (⟨0, ht0⟩ : Ici (0 : ℝ)) ⟨s, hs_pos.le⟩) < ε
      rw [dist_self, max_eq_right dist_nonneg]
      change |0 - s| < ε
      rwa [zero_sub, abs_neg, abs_of_pos hs_pos]
  exact ⟨hBopen, haB, hP_pre, hB_dense⟩

/-- Open complex annulus `c₀ < ‖a‖ < R` inside `closedBall (0 : ℂ) R` is preconnected. -/
theorem isPreconnected_complex_annulus {c₀ R : ℝ} (hc₀ : 0 ≤ c₀) (hR : c₀ < R) :
    IsPreconnected ({a : closedBall (0 : ℂ) R | c₀ < ‖a.val‖ ∧ ‖a.val‖ < R}) := by
  let dom : Set (ℝ × ℝ) := Ioo c₀ R ×ˢ univ
  have hdom : IsPreconnected dom := (convex_Ioo c₀ R).isPreconnected.prod isPreconnected_univ
  let f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hf : Continuous f :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have heq : (Subtype.val : closedBall (0 : ℂ) R → ℂ) ''
      {a | c₀ < ‖a.val‖ ∧ ‖a.val‖ < R} = f '' dom := by
    ext c
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      exact ⟨(‖a.val‖, Complex.arg a.val), ⟨⟨h1, h2⟩, trivial⟩, Complex.norm_mul_exp_arg_mul_I a.val⟩
    · rintro ⟨⟨r, θ⟩, ⟨⟨h1, h2⟩, _⟩, rfl⟩
      have hrp : 0 < r := hc₀.trans_lt h1
      have hn : ‖f (r, θ)‖ = r := by
        change ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨⟨f (r, θ), mem_closedBall_zero_iff.mpr (by rw [hn]; exact h2.le)⟩,
        ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, rfl⟩
  rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image, heq]
  exact hdom.image f hf.continuousOn

/-- On `closedBall 0 R × closedBall 0 normalRadius`, the open outer collar
`c₀ < ‖a‖ < R, ‖b‖ < normalRadius` is preconnected and dense in `{w | c₀ < ‖w.1‖}`. -/
theorem outer_collar_preconnected_dense {c₀ R : ℝ} (hc₀ : 0 ≤ c₀) (hR : c₀ < R) :
    let U : Set (closedBall (0 : ℂ) R × closedBall (0 : ℂ) normalRadius) := {w | c₀ < ‖w.1.val‖}
    let P : Set (closedBall (0 : ℂ) R × closedBall (0 : ℂ) normalRadius) :=
      {a | c₀ < ‖a.val‖ ∧ ‖a.val‖ < R} ×ˢ {b | ‖b.val‖ < normalRadius}
    IsPreconnected P ∧ U ⊆ closure P := by
  intro U P
  have hP_pre : IsPreconnected P := by
    refine (isPreconnected_complex_annulus hc₀ hR).prod ?_
    have heq : (Subtype.val : closedBall (0 : ℂ) normalRadius → ℂ) ''
        {b | ‖b.val‖ < normalRadius} = ball (0 : ℂ) normalRadius := by
      ext c; constructor
      · rintro ⟨b, hb, rfl⟩; exact mem_ball_zero_iff.mpr hb
      · intro hc; exact ⟨⟨c, ball_subset_closedBall hc⟩, mem_ball_zero_iff.mp hc, rfl⟩
    rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image, heq]
    exact (convex_ball (0 : ℂ) normalRadius).isPreconnected
  have hU_cl : U ⊆ closure P := by
    rintro ⟨a, b⟩ hab
    rw [Metric.mem_closure_iff]
    intro ε hε
    have ha_pos : 0 < ‖a.val‖ := hc₀.trans_lt hab
    have hRpos : 0 < R := hc₀.trans_lt hR
    have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
    have hden : 0 < 2 * (R + normalRadius) := by linarith
    let t := max (1 - ε / (2 * (R + normalRadius))) ((1 + c₀ / ‖a.val‖) / 2)
    have ht_lt1 : t < 1 := by
      apply max_lt
      · have := div_pos hε hden; linarith
      · have : c₀ / ‖a.val‖ < 1 := (div_lt_one ha_pos).mpr hab; linarith
    have ht_c0 : c₀ / ‖a.val‖ < t :=
      lt_of_lt_of_le (by have : c₀ / ‖a.val‖ < 1 := (div_lt_one ha_pos).mpr hab; linarith)
        (le_max_right _ _)
    have ht_pos : 0 < t := lt_of_le_of_lt (div_nonneg hc₀ ha_pos.le) ht_c0
    let a' : closedBall (0 : ℂ) R :=
      ⟨(t : ℂ) * a.val, mem_closedBall_zero_iff.mpr (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht_lt1.le).trans (mem_closedBall_zero_iff.mp a.property))⟩
    let b' : closedBall (0 : ℂ) normalRadius :=
      ⟨(t : ℂ) * b.val, mem_closedBall_zero_iff.mpr (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht_lt1.le).trans (mem_closedBall_zero_iff.mp b.property))⟩
    have ha'1 : c₀ < ‖a'.val‖ := by
      change c₀ < ‖(t : ℂ) * a.val‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact (div_lt_iff₀ ha_pos).mp ht_c0
    have ha'2 : ‖a'.val‖ < R := by
      change ‖(t : ℂ) * a.val‖ < R
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_left ha_pos ht_lt1) (mem_closedBall_zero_iff.mp a.property)
    have hb' : ‖b'.val‖ < normalRadius := by
      change ‖(t : ℂ) * b.val‖ < normalRadius
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have hbR : ‖b.val‖ ≤ normalRadius := mem_closedBall_zero_iff.mp b.property
      nlinarith
    refine ⟨(a', b'), ⟨⟨ha'1, ha'2⟩, hb'⟩, ?_⟩
    have h1mt : 1 - t ≤ ε / (2 * (R + normalRadius)) := by
      have := le_max_left (1 - ε / (2 * (R + normalRadius))) ((1 + c₀ / ‖a.val‖) / 2)
      linarith
    have hd1 : dist a a' < ε := by
      change dist a.val ((t : ℂ) * a.val) < ε
      rw [dist_eq_norm, show a.val - (t : ℂ) * a.val = ((1 - t : ℝ) : ℂ) * a.val by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have haR : ‖a.val‖ ≤ R := mem_closedBall_zero_iff.mp a.property
      calc (1 - t) * ‖a.val‖ ≤ (ε / (2 * (R + normalRadius))) * R :=
            mul_le_mul h1mt haR (norm_nonneg _) (div_nonneg hε.le hden.le)
        _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
    have hd2 : dist b b' < ε := by
      change dist b.val ((t : ℂ) * b.val) < ε
      rw [dist_eq_norm, show b.val - (t : ℂ) * b.val = ((1 - t : ℝ) : ℂ) * b.val by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hbR : ‖b.val‖ ≤ normalRadius := mem_closedBall_zero_iff.mp b.property
      calc (1 - t) * ‖b.val‖ ≤ (ε / (2 * (R + normalRadius))) * normalRadius :=
            mul_le_mul h1mt hbR (norm_nonneg _) (div_nonneg hε.le hden.le)
        _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
    exact max_lt hd1 hd2
  exact ⟨hP_pre, hU_cl⟩

end Poincare4D.R10F.R44
