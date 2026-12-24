import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_01A_ModelPrimitives4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Close-2 Part 01B: 2D Parabolic Lens Map `close2Psi2` & Full 4D Collar Embedding `close2CollarEmbed`

Builds on `Close2_01A_ModelPrimitives4D.lean` to construct:
1. `close2SlopeH`: exact parametric integral divided-difference of `Real.smoothTransition`
   (`(1 - s) * close2SlopeH s = 2 * Real.smoothTransition (1 - s / 2) - 1`, `C^∞`, `> 0` on `s ≤ 3/2`).
2. `close2FComp`, `close2Phi1`, `close2SlopeS`, `close2Psi2Pre`: global `C^∞` diffeomorphism of `Euc 2`
   sending `{w₁ = close2G0 w₀}` EXACTLY onto `{z₁ = 1 - z₀²}` (`parabSheetG₂`) and
   `{w₁ = -1/2}` EXACTLY onto `{z₁ = z₀² - 1}` (`parabSheetF₂`), mapping `(0, 0) ↦ (0, 0)` and
   `(±1/√2, -1/2) ↦ (±1, 0)`.
3. `close2OuterCompress` & `close2InnerPush`: global `C^∞` diffeomorphisms of `Euc 2` fixing
   `parabSheetF₂ ∪ parabSheetG₂` pointwise and pushing `{‖w‖ ≥ 3/128}` strictly into
   `Metric.thickening (r_e / 2) parabLensBdry2D`.
4. `close2CollarEmbed (r_e : ℝ) : Euc4 → Euc4`: global `C^∞` diffeomorphism of `Euc4` whose
   restriction to the open bidisc `close2BidiscDomain` maps the outer-collar domain
   `{3/16 ≤ ‖u‖ < 5/4, ‖v‖ < 5/4}` into `Metric.thickening r_e parabLensBdry4D`, maps
   `{‖u‖ ≤ 1/2, v = 0}` strictly into `parabLensInt4D`, hits `(0, ±1, 0, 0)` at
   `fingerPosPt`/`fingerNegPt`, and pulls back `parabSheetG` into `thickModelSheetA'` and
   `parabSheetF` into `thickModelSheetB` on `twistedWhitneyCollarDomain`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Topology unitInterval Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Exact `C^∞` Divided Difference `close2SlopeH` & Horizontal Compression `close2Phi1` -/

section SlopeAndPhi1

/-- Exact `C^∞` divided-difference integral:
`close2SlopeH s = ∫ θ in 0..1, deriv Real.smoothTransition (1/2 + ((1 - s)/2) * θ)`. -/
def close2SlopeH (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, deriv Real.smoothTransition (1 / 2 + ((1 - s) / 2) * θ)

lemma contDiff_deriv_smoothTransition : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
  (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2

lemma contDiff_close2SlopeH : ContDiff ℝ ∞ close2SlopeH := by
  have hF : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => deriv Real.smoothTransition (1 / 2 + ((1 - p.1) / 2) * p.2)) Set.univ := by
    have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1 / 2 + ((1 - p.1) / 2) * p.2) :=
      contDiff_const.add (((contDiff_const.sub contDiff_fst).div_const 2).mul contDiff_snd)
    exact (contDiff_deriv_smoothTransition.comp harg).contDiffOn
  exact contDiffOn_univ.mp
    (contDiffOn_intervalIntegral_zero_one_infty isOpen_univ isOpen_univ (Set.subset_univ _) hF)

lemma smoothTransition_half : Real.smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
  have h := close2_smoothTransition_symm_add (1 / 2 : ℝ)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

lemma close2SlopeH_mul_sub (s : ℝ) :
    (1 - s) * close2SlopeH s = 2 * Real.smoothTransition (1 - s / 2) - 1 := by
  by_cases hs : s = 1
  · subst hs; norm_num [smoothTransition_half]
  · set F : ℝ → ℝ := fun θ => Real.smoothTransition (1 / 2 + ((1 - s) / 2) * θ)
    have hF_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (((1 - s) / 2) * deriv Real.smoothTransition (1 / 2 + ((1 - s) / 2) * θ)) θ := by
      intro θ _
      have hd_st := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
        (1 / 2 + ((1 - s) / 2) * θ)).hasDerivAt
      have hd_lin : HasDerivAt (fun t : ℝ => 1 / 2 + ((1 - s) / 2) * t) ((1 - s) / 2) θ := by
        simpa using (hasDerivAt_const θ (1 / 2 : ℝ)).fun_add ((hasDerivAt_id θ).const_mul ((1 - s) / 2))
      rw [show ((1 - s) / 2) * deriv Real.smoothTransition (1 / 2 + ((1 - s) / 2) * θ) =
          deriv Real.smoothTransition (1 / 2 + ((1 - s) / 2) * θ) * ((1 - s) / 2) by ring]
      exact hd_st.comp θ hd_lin
    have hint : IntervalIntegrable
        (fun θ : ℝ => ((1 - s) / 2) * deriv Real.smoothTransition (1 / 2 + ((1 - s) / 2) * θ))
        volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      exact continuous_const.mul (contDiff_deriv_smoothTransition.continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    have hF0 : F 0 = 1 / 2 := by dsimp only [F]; rw [mul_zero, add_zero]; exact smoothTransition_half
    have hF1 : F 1 = Real.smoothTransition (1 - s / 2) := by
      dsimp only [F]; congr 1; ring
    rw [hF0, hF1] at hftc
    unfold close2SlopeH
    linarith

lemma close2SlopeH_pos (s : ℝ) : 0 < close2SlopeH s := by
  unfold close2SlopeH
  have hcont : Continuous (fun θ : ℝ => deriv Real.smoothTransition (1 / 2 + ((1 - s) / 2) * θ)) :=
    contDiff_deriv_smoothTransition.continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))
  have hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ deriv Real.smoothTransition (1 / 2 + ((1 - s) / 2) * θ) := fun θ _ => by
    by_cases h0 : 1 / 2 + ((1 - s) / 2) * θ ≤ 0
    · rcases lt_or_eq_of_le h0 with hlt | heq
      · have hev : Real.smoothTransition =ᶠ[𝓝 (1 / 2 + ((1 - s) / 2) * θ)] fun _ => 0 :=
          Filter.mem_of_superset (Iio_mem_nhds hlt) fun t ht =>
            Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
        rw [hev.deriv_eq, deriv_const]
      · rw [heq]
        have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 0
        have hd_left : HasDerivWithinAt Real.smoothTransition 0 (Set.Iio 0) 0 :=
          (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (0 : ℝ)).congr
            (fun t ht => Real.smoothTransition.zero_of_nonpos (le_of_lt ht))
            (Real.smoothTransition.zero_of_nonpos le_rfl)
        have hEq : deriv Real.smoothTransition 0 = 0 :=
          ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iio 0)).derivWithin
            (uniqueDiffWithinAt_Iio 0)).symm.trans (hd_left.derivWithin (uniqueDiffWithinAt_Iio 0))
        rw [hEq]
    · push Not at h0
      by_cases h1 : 1 ≤ 1 / 2 + ((1 - s) / 2) * θ
      · rcases lt_or_eq_of_le h1 with hgt | heq
        · have hev : Real.smoothTransition =ᶠ[𝓝 (1 / 2 + ((1 - s) / 2) * θ)] fun _ => 1 :=
            Filter.mem_of_superset (Ioi_mem_nhds hgt) fun t ht =>
              Real.smoothTransition.one_of_one_le (le_of_lt ht)
          rw [hev.deriv_eq, deriv_const]
        · rw [← heq]
          have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 1
          have hd_right : HasDerivWithinAt Real.smoothTransition 0 (Set.Ioi 1) 1 :=
            (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi 1) (1 : ℝ)).congr
              (fun t ht => Real.smoothTransition.one_of_one_le (le_of_lt ht))
              (Real.smoothTransition.one_of_one_le le_rfl)
          have hEq : deriv Real.smoothTransition 1 = 0 :=
            ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 1)).derivWithin
              (uniqueDiffWithinAt_Ioi 1)).symm.trans (hd_right.derivWithin (uniqueDiffWithinAt_Ioi 1))
          rw [hEq]
      · push Not at h1
        exact (deriv_smoothTransition_pos h0 h1).le
  have hpos0 : 0 < deriv Real.smoothTransition (1 / 2 + ((1 - s) / 2) * 0) := by
    simp only [mul_zero, add_zero]
    exact deriv_smoothTransition_pos (by norm_num) (by norm_num)
  exact intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun θ hθ => hnonneg θ ⟨hθ.1.le, hθ.2⟩) ⟨0, ⟨le_rfl, zero_le_one⟩, hpos0⟩

attribute [irreducible] close2SlopeH

/-- Smooth bounded strictly-increasing compression `F_comp(α, u)` (`0 < α`):
equals `u` on `u ≤ α`, strictly positive derivative everywhere, and `< 3 * α` everywhere. -/
def close2FComp (α u : ℝ) : ℝ :=
  if u ≤ α then u
  else
    let ψ := Real.smoothTransition (u / α - 1)
    u * (1 - ψ) + (3 * α - α ^ 2 / u) * ψ

lemma close2FComp_eq_self {α u : ℝ} (hu : u ≤ α) : close2FComp α u = u := by
  simp [close2FComp, hu]

lemma close2FComp_eq_formula {α u : ℝ} (hα : 0 < α) (hu : α / 2 < u) :
    close2FComp α u = u * (1 - Real.smoothTransition (u / α - 1)) +
      (3 * α - α ^ 2 / u) * Real.smoothTransition (u / α - 1) := by
  unfold close2FComp
  split_ifs with hle
  · have hψ : Real.smoothTransition (u / α - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hα]; exact hle)
    rw [hψ]; ring
  · rfl

lemma contDiff_close2FComp {α : ℝ} (hα : 0 < α) : ContDiff ℝ ∞ (close2FComp α) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge u α with hlt | hge
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    exact Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs => close2FComp_eq_self (le_of_lt hs)
  · have hu_gt : α / 2 < u := by linarith
    have hcd : ContDiffAt ℝ ∞
        (fun s : ℝ => s * (1 - Real.smoothTransition (s / α - 1)) +
          (3 * α - α ^ 2 / s) * Real.smoothTransition (s / α - 1)) u := by
      have hψ : ContDiffAt ℝ ∞ (fun s : ℝ => Real.smoothTransition (s / α - 1)) u :=
        (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const α).sub contDiff_const)).contDiffAt
      have hdiv : ContDiffAt ℝ ∞ (fun s : ℝ => α ^ 2 / s) u :=
        contDiffAt_const.div contDiffAt_id (by linarith)
      exact (contDiffAt_id.mul (contDiffAt_const.sub hψ)).add ((contDiffAt_const.sub hdiv).mul hψ)
    refine hcd.congr_of_eventuallyEq ?_
    exact Filter.mem_of_superset (Ioi_mem_nhds hu_gt) fun s hs => close2FComp_eq_formula hα hs

lemma deriv_close2FComp_pos {α : ℝ} (hα : 0 < α) (u : ℝ) :
    0 < deriv (close2FComp α) u := by
  rcases lt_or_ge u α with hlt | hge
  · have hev : close2FComp α =ᶠ[𝓝 u] id :=
      Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs => close2FComp_eq_self (le_of_lt hs)
    rw [hev.deriv_eq]; simp
  · have hu_pos : 0 < u := by linarith
    have hu_gt : α / 2 < u := by linarith
    have hev : close2FComp α =ᶠ[𝓝 u]
        fun s => s * (1 - Real.smoothTransition (s / α - 1)) +
          (3 * α - α ^ 2 / s) * Real.smoothTransition (s / α - 1) :=
      Filter.mem_of_superset (Ioi_mem_nhds hu_gt) fun s hs => close2FComp_eq_formula hα hs
    rw [hev.deriv_eq]
    set ψ := Real.smoothTransition (u / α - 1)
    set ψ' := deriv Real.smoothTransition (u / α - 1) / α
    have hψ_hd : HasDerivAt (fun s : ℝ => Real.smoothTransition (s / α - 1)) ψ' u := by
      have h1 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (u / α - 1)).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => s / α - 1) (1 / α) u := by
        simpa using ((hasDerivAt_id u).div_const α).sub_const 1
      rw [show ψ' = deriv Real.smoothTransition (u / α - 1) * (1 / α) by dsimp only [ψ']; ring]
      exact h1.comp u h2
    have hL2_hd : HasDerivAt (fun s : ℝ => 3 * α - α ^ 2 / s) (α ^ 2 / u ^ 2) u := by
      have hinv : HasDerivAt (fun s : ℝ => α ^ 2 / s) (-(α ^ 2 / u ^ 2)) u := by
        have h := (hasDerivAt_inv hu_pos.ne').const_mul (α ^ 2)
        rw [show -(α ^ 2 / u ^ 2) = α ^ 2 * -(u ^ 2)⁻¹ by ring]
        simpa only [div_eq_mul_inv] using h
      simpa using (hasDerivAt_const u (3 * α)).fun_sub hinv
    have htot : HasDerivAt (fun s : ℝ => s * (1 - Real.smoothTransition (s / α - 1)) +
        (3 * α - α ^ 2 / s) * Real.smoothTransition (s / α - 1))
        (1 * (1 - Real.smoothTransition (u / α - 1)) + u * (0 - ψ') +
          (α ^ 2 / u ^ 2 * Real.smoothTransition (u / α - 1) + (3 * α - α ^ 2 / u) * ψ')) u :=
      ((hasDerivAt_id u).fun_mul ((hasDerivAt_const u (1 : ℝ)).fun_sub hψ_hd)).fun_add
        (hL2_hd.fun_mul hψ_hd)
    have hder_eq : deriv (fun s : ℝ => s * (1 - Real.smoothTransition (s / α - 1)) +
        (3 * α - α ^ 2 / s) * Real.smoothTransition (s / α - 1)) u =
        (1 - ψ) + (α ^ 2 / u ^ 2) * ψ + ((3 * α - α ^ 2 / u) - u) * ψ' := by
      rw [htot.deriv]; dsimp only [ψ, ψ']; ring
    rw [hder_eq]
    have hψ0 : 0 ≤ ψ := Real.smoothTransition.nonneg _
    have hψ1 : ψ ≤ 1 := Real.smoothTransition.le_one _
    have hpos1 : 0 < (1 - ψ) + (α ^ 2 / u ^ 2) * ψ := by
      have ha : 0 < α ^ 2 / u ^ 2 := by positivity
      rcases eq_or_lt_of_le hψ1 with h1 | hlt1
      · rw [h1]; linarith
      · have : 0 ≤ (α ^ 2 / u ^ 2) * ψ := mul_nonneg ha.le hψ0
        linarith
    have hterm2 : 0 ≤ ((3 * α - α ^ 2 / u) - u) * ψ' := by
      by_cases hu2 : 2 * α ≤ u
      · -- On `u ≥ 2 α`, `u / α - 1 ≥ 1`, so `ψ' = 0`:
        have hψ'_zero : deriv Real.smoothTransition (u / α - 1) = 0 := by
          have hge1 : 1 ≤ u / α - 1 := by rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hα]; linarith
          rcases lt_or_eq_of_le hge1 with hgt1 | heq1
          · have hev1 : Real.smoothTransition =ᶠ[𝓝 (u / α - 1)] fun _ => 1 :=
              Filter.mem_of_superset (Ioi_mem_nhds hgt1) fun t ht =>
                Real.smoothTransition.one_of_one_le (le_of_lt ht)
            rw [hev1.deriv_eq, deriv_const]
          · rw [← heq1]
            have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 1
            have hd_right : HasDerivWithinAt Real.smoothTransition 0 (Set.Ioi 1) 1 :=
              (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi 1) (1 : ℝ)).congr
                (fun t ht => Real.smoothTransition.one_of_one_le (le_of_lt ht))
                (Real.smoothTransition.one_of_one_le le_rfl)
            exact ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 1)).derivWithin
              (uniqueDiffWithinAt_Ioi 1)).symm.trans (hd_right.derivWithin (uniqueDiffWithinAt_Ioi 1))
        dsimp only [ψ']; rw [hψ'_zero, zero_div, mul_zero]
      · push Not at hu2
        have hdiff_nn : 0 ≤ (3 * α - α ^ 2 / u) - u := by
          have hEq : (3 * α - α ^ 2 / u) - u = (α ^ 2 + (u - α) * (2 * α - u)) / u := by
            field_simp [hu_pos.ne']; ring
          rw [hEq]
          exact div_nonneg (by nlinarith [sq_nonneg α]) hu_pos.le
        have hψ'_nn : 0 ≤ ψ' := by
          dsimp only [ψ']
          refine div_nonneg ?_ hα.le
          rcases eq_or_lt_of_le hge with rfl | hgt
          · have heq0 : α / α - 1 = 0 := by field_simp [hα.ne']; ring
            rw [heq0]
            have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 0
            have hd_left : HasDerivWithinAt Real.smoothTransition 0 (Set.Iio 0) 0 :=
              (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (0 : ℝ)).congr
                (fun t ht => Real.smoothTransition.zero_of_nonpos (le_of_lt ht))
                (Real.smoothTransition.zero_of_nonpos le_rfl)
            have hEq : deriv Real.smoothTransition 0 = 0 :=
              ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iio 0)).derivWithin
                (uniqueDiffWithinAt_Iio 0)).symm.trans (hd_left.derivWithin (uniqueDiffWithinAt_Iio 0))
            rw [hEq]
          · exact (deriv_smoothTransition_pos (by rw [sub_pos, one_lt_div hα]; exact hgt)
              (by rw [sub_lt_iff_lt_add, one_add_one_eq_two, div_lt_iff₀ hα]; linarith)).le
        exact mul_nonneg hdiff_nn hψ'_nn
    linarith

lemma strictMono_close2FComp {α : ℝ} (hα : 0 < α) : StrictMono (close2FComp α) :=
  strictMono_of_deriv_pos (deriv_close2FComp_pos hα)

lemma close2FComp_lt_three {α : ℝ} (hα : 0 < α) (u : ℝ) : close2FComp α u < 3 * α := by
  by_cases hu : u ≤ α
  · rw [close2FComp_eq_self hu]; linarith
  · push Not at hu
    rw [close2FComp_eq_formula hα (by linarith)]
    set ψ := Real.smoothTransition (u / α - 1)
    have hψ0 : 0 ≤ ψ := Real.smoothTransition.nonneg _
    have hψ1 : ψ ≤ 1 := Real.smoothTransition.le_one _
    have hu_pos : 0 < u := by linarith
    have hpos : 0 < α ^ 2 / u := by positivity
    by_cases hu2 : 2 * α ≤ u
    · have hψ_eq : ψ = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hα]; linarith)
      rw [hψ_eq]; linarith
    · push Not at hu2
      rcases eq_or_lt_of_le hψ0 with h0 | hψ_pos
      · rw [← h0]; linarith
      · have h1 : (3 * α - u) * (1 - ψ) ≥ 0 := mul_nonneg (by linarith) (by linarith)
        have h2 : (α ^ 2 / u) * ψ > 0 := mul_pos hpos hψ_pos
        linarith

lemma close2FComp_ge_of_ge {α u : ℝ} (hα : 0 < α) (hu : α ≤ u) : α ≤ close2FComp α u := by
  have := (strictMono_close2FComp hα).monotone hu
  rwa [close2FComp_eq_self le_rfl] at this

/-- Horizontal compression `φ₁(α, w₁)`: equals `√2 * w₁` on `2 w₁² ≤ 1 + α`, strictly increasing `C^∞`
with `deriv > 0` everywhere, and `φ₁(α, w₁)² < 1 + 3 * α` everywhere! -/
def close2Phi1 (α w₁ : ℝ) : ℝ :=
  if 2 * w₁ ^ 2 ≤ 1 + α then Real.sqrt 2 * w₁
  else (if 0 ≤ w₁ then 1 else -1) * Real.sqrt (1 + close2FComp α (2 * w₁ ^ 2 - 1))

lemma close2Phi1_eq_linear {α w₁ : ℝ} (hw : 2 * w₁ ^ 2 ≤ 1 + α) :
    close2Phi1 α w₁ = Real.sqrt 2 * w₁ := by
  simp [close2Phi1, hw]

lemma close2Phi1_eq_pos_formula {α w₁ : ℝ} (hα : 0 < α) (hw0 : 0 < w₁) (hw : 1 < 2 * w₁ ^ 2) :
    close2Phi1 α w₁ = Real.sqrt (1 + close2FComp α (2 * w₁ ^ 2 - 1)) := by
  unfold close2Phi1
  split_ifs with hle hge
  · rw [close2FComp_eq_self (by linarith), show 1 + (2 * w₁ ^ 2 - 1) = (Real.sqrt 2 * w₁) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring,
      Real.sqrt_sq (by positivity)]
  · simp
  · exfalso; linarith

lemma close2Phi1_eq_neg_formula {α w₁ : ℝ} (hα : 0 < α) (hw0 : w₁ < 0) (hw : 1 < 2 * w₁ ^ 2) :
    close2Phi1 α w₁ = -Real.sqrt (1 + close2FComp α (2 * w₁ ^ 2 - 1)) := by
  unfold close2Phi1
  split_ifs with hle hge
  · have hneg : 0 ≤ -w₁ := by linarith
    rw [close2FComp_eq_self (by linarith), show 1 + (2 * w₁ ^ 2 - 1) = (Real.sqrt 2 * (-w₁)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring,
      Real.sqrt_sq (by positivity)]
    ring
  · exfalso; linarith
  · simp

lemma contDiff_close2Phi1 {α : ℝ} (hα : 0 < α) : ContDiff ℝ ∞ (close2Phi1 α) := by
  rw [contDiff_iff_contDiffAt]
  intro w₁
  by_cases hlt : 2 * w₁ ^ 2 < 1 + α
  · have hopen : IsOpen {t : ℝ | 2 * t ^ 2 < 1 + α} :=
      isOpen_lt (continuous_const.mul (continuous_id.pow 2)) continuous_const
    refine ((contDiff_const (c := Real.sqrt 2)).mul contDiff_id).contDiffAt.congr_of_eventuallyEq ?_
    exact Filter.mem_of_superset (hopen.mem_nhds hlt) fun t ht => close2Phi1_eq_linear (le_of_lt ht)
  · push Not at hlt
    have hgt1 : 1 < 2 * w₁ ^ 2 := by linarith
    have hrad_pos : ∀ t : ℝ, 1 < 2 * t ^ 2 → 0 < 1 + close2FComp α (2 * t ^ 2 - 1) := fun t ht => by
      have h0 : 0 < close2FComp α (2 * t ^ 2 - 1) := by
        have := strictMono_close2FComp hα (show (0 : ℝ) < 2 * t ^ 2 - 1 by linarith)
        rwa [close2FComp_eq_self (by linarith : (0 : ℝ) ≤ α)] at this
      linarith
    have hrad_cd : ContDiff ℝ ∞ (fun t : ℝ => 1 + close2FComp α (2 * t ^ 2 - 1)) :=
      contDiff_const.add ((contDiff_close2FComp hα).comp ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const))
    have hsqrt_cd : ContDiffAt ℝ ∞ (fun t : ℝ => Real.sqrt (1 + close2FComp α (2 * t ^ 2 - 1))) w₁ :=
      hrad_cd.contDiffAt.sqrt (hrad_pos w₁ hgt1).ne'
    have hopen1 : IsOpen {t : ℝ | 1 < 2 * t ^ 2} :=
      isOpen_lt continuous_const (continuous_const.mul (continuous_id.pow 2))
    rcases lt_or_gt_of_ne (show w₁ ≠ 0 by intro h0; rw [h0] at hgt1; norm_num at hgt1) with hneg | hpos
    · refine hsqrt_cd.neg.congr_of_eventuallyEq ?_
      exact Filter.mem_of_superset ((isOpen_Iio.inter hopen1).mem_nhds ⟨hneg, hgt1⟩) fun t ht =>
        close2Phi1_eq_neg_formula hα ht.1 ht.2
    · refine hsqrt_cd.congr_of_eventuallyEq ?_
      exact Filter.mem_of_superset ((isOpen_Ioi.inter hopen1).mem_nhds ⟨hpos, hgt1⟩) fun t ht =>
        close2Phi1_eq_pos_formula hα ht.1 ht.2

lemma deriv_close2Phi1_pos {α : ℝ} (hα : 0 < α) (w₁ : ℝ) :
    0 < deriv (close2Phi1 α) w₁ := by
  by_cases hlt : 2 * w₁ ^ 2 < 1 + α
  · have hopen : IsOpen {t : ℝ | 2 * t ^ 2 < 1 + α} :=
      isOpen_lt (continuous_const.mul (continuous_id.pow 2)) continuous_const
    have hev : close2Phi1 α =ᶠ[𝓝 w₁] fun t => Real.sqrt 2 * t :=
      Filter.mem_of_superset (hopen.mem_nhds hlt) fun t ht => close2Phi1_eq_linear (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    exact Real.sqrt_pos.mpr (by norm_num)
  · push Not at hlt
    have hgt1 : 1 < 2 * w₁ ^ 2 := by linarith
    have hrad_pos : 0 < 1 + close2FComp α (2 * w₁ ^ 2 - 1) := by
      have := close2FComp_ge_of_ge hα (by linarith : α ≤ 2 * w₁ ^ 2 - 1)
      linarith
    have hopen1 : IsOpen {t : ℝ | 1 < 2 * t ^ 2} :=
      isOpen_lt continuous_const (continuous_const.mul (continuous_id.pow 2))
    have hd_inner : HasDerivAt (fun t : ℝ => 1 + close2FComp α (2 * t ^ 2 - 1))
        (deriv (close2FComp α) (2 * w₁ ^ 2 - 1) * (4 * w₁)) w₁ := by
      have h1 := ((contDiff_close2FComp hα).differentiable (by simp) (2 * w₁ ^ 2 - 1)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2 - 1) (4 * w₁) w₁ := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * w₁) w₁ := by
          simpa using hasDerivAt_pow 2 w₁
        rw [show (4 * w₁ : ℝ) = 2 * (2 * w₁) by ring]
        exact (hsq.const_mul 2).sub_const 1
      simpa using (hasDerivAt_const w₁ (1 : ℝ)).fun_add (h1.comp w₁ h2)
    have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 + close2FComp α (2 * t ^ 2 - 1)))
        ((deriv (close2FComp α) (2 * w₁ ^ 2 - 1) * (4 * w₁)) /
          (2 * Real.sqrt (1 + close2FComp α (2 * w₁ ^ 2 - 1)))) w₁ :=
      hd_inner.sqrt hrad_pos.ne'
    have hdf_pos : 0 < deriv (close2FComp α) (2 * w₁ ^ 2 - 1) := deriv_close2FComp_pos hα _
    have hsq_pos : 0 < Real.sqrt (1 + close2FComp α (2 * w₁ ^ 2 - 1)) := Real.sqrt_pos.mpr hrad_pos
    rcases lt_or_gt_of_ne (show w₁ ≠ 0 by intro h0; rw [h0] at hgt1; norm_num at hgt1) with hneg | hpos
    · have hev : close2Phi1 α =ᶠ[𝓝 w₁] fun t => -Real.sqrt (1 + close2FComp α (2 * t ^ 2 - 1)) :=
        Filter.mem_of_superset ((isOpen_Iio.inter hopen1).mem_nhds ⟨hneg, hgt1⟩) fun t ht =>
          close2Phi1_eq_neg_formula hα ht.1 ht.2
      rw [hev.deriv_eq, hd_sqrt.fun_neg.deriv]
      have hnum : 0 < -(deriv (close2FComp α) (2 * w₁ ^ 2 - 1) * (4 * w₁)) := by nlinarith
      rw [← neg_div]
      exact div_pos hnum (by positivity)
    · have hev : close2Phi1 α =ᶠ[𝓝 w₁] fun t => Real.sqrt (1 + close2FComp α (2 * t ^ 2 - 1)) :=
        Filter.mem_of_superset ((isOpen_Ioi.inter hopen1).mem_nhds ⟨hpos, hgt1⟩) fun t ht =>
          close2Phi1_eq_pos_formula hα ht.1 ht.2
      rw [hev.deriv_eq, hd_sqrt.deriv]
      exact div_pos (by nlinarith) (by positivity)

lemma strictMono_close2Phi1 {α : ℝ} (hα : 0 < α) : StrictMono (close2Phi1 α) :=
  strictMono_of_deriv_pos (deriv_close2Phi1_pos hα)

lemma close2Phi1_sq_lt {α : ℝ} (hα : 0 < α) (w₁ : ℝ) :
    close2Phi1 α w₁ ^ 2 < 1 + 3 * α := by
  unfold close2Phi1
  split_ifs with hle hge
  · rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · have hge_f := close2FComp_ge_of_ge hα (by linarith : α ≤ 2 * w₁ ^ 2 - 1)
    rw [one_mul, Real.sq_sqrt (by linarith)]
    linarith [close2FComp_lt_three hα (2 * w₁ ^ 2 - 1)]
  · have hge_f := close2FComp_ge_of_ge hα (by linarith : α ≤ 2 * w₁ ^ 2 - 1)
    rw [mul_pow, neg_one_sq, one_mul, Real.sq_sqrt (by linarith)]
    linarith [close2FComp_lt_three hα (2 * w₁ ^ 2 - 1)]

lemma close2Phi1_sq_gt_one {α w₁ : ℝ} (hα : 0 < α) (hw : 1 < 2 * w₁ ^ 2) :
    1 < close2Phi1 α w₁ ^ 2 := by
  unfold close2Phi1
  split_ifs with hle hge
  · rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hw
  · have hge_f := close2FComp_ge_of_ge hα (by linarith : α ≤ 2 * w₁ ^ 2 - 1)
    rw [one_mul, Real.sq_sqrt (by linarith)]; linarith
  · have hge_f := close2FComp_ge_of_ge hα (by linarith : α ≤ 2 * w₁ ^ 2 - 1)
    rw [mul_pow, neg_one_sq, one_mul, Real.sq_sqrt (by linarith)]; linarith

lemma close2Phi1_zero {α : ℝ} (hα : 0 < α) : close2Phi1 α 0 = 0 := by
  rw [close2Phi1_eq_linear (by linarith)]; ring

lemma close2Phi1_pos_dp {α : ℝ} (hα : 0 < α) : close2Phi1 α (Real.sqrt (1 / 2)) = 1 := by
  have hsq : 2 * Real.sqrt (1 / 2) ^ 2 = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [close2Phi1_eq_linear (by linarith), ← Real.sqrt_mul (by norm_num)]; norm_num

lemma close2Phi1_neg_dp {α : ℝ} (hα : 0 < α) : close2Phi1 α (-Real.sqrt (1 / 2)) = -1 := by
  have hsq : 2 * (-Real.sqrt (1 / 2)) ^ 2 = 1 := by
    rw [neg_sq, Real.sq_sqrt (by norm_num)]; norm_num
  rw [close2Phi1_eq_linear (by linarith), mul_neg, ← Real.sqrt_mul (by norm_num)]; norm_num

/-- Exact `C^∞` positive vertical slope `close2SlopeS α w₁` gluing `2 / close2SlopeH (2 w₁²)`
with `2 * (close2Phi1 α w₁ ^ 2 - 1) / (1 - 2 * st(1 - w₁²))` identically on `{1 < 2 w₁² < 1 + α}`! -/
def close2SlopeS (α w₁ : ℝ) : ℝ :=
  if 2 * w₁ ^ 2 ≤ 1 + α then 2 / close2SlopeH (2 * w₁ ^ 2)
  else 2 * (close2Phi1 α w₁ ^ 2 - 1) / (1 - 2 * Real.smoothTransition (1 - w₁ ^ 2))

lemma close2SlopeS_eq_inner {α w₁ : ℝ} (hw : 2 * w₁ ^ 2 ≤ 1 + α) :
    close2SlopeS α w₁ = 2 / close2SlopeH (2 * w₁ ^ 2) := by
  simp [close2SlopeS, hw]

lemma close2SlopeS_eq_outer {α w₁ : ℝ} (hw : 1 < 2 * w₁ ^ 2) :
    close2SlopeS α w₁ = 2 * (close2Phi1 α w₁ ^ 2 - 1) / (1 - 2 * Real.smoothTransition (1 - w₁ ^ 2)) := by
  unfold close2SlopeS
  split_ifs with hle
  · have hmul := close2SlopeH_mul_sub (2 * w₁ ^ 2)
    have harg : 1 - 2 * w₁ ^ 2 / 2 = 1 - w₁ ^ 2 := by ring
    rw [harg] at hmul
    have hden_eq : 1 - 2 * Real.smoothTransition (1 - w₁ ^ 2) = (2 * w₁ ^ 2 - 1) * close2SlopeH (2 * w₁ ^ 2) := by
      linarith
    have hphi : close2Phi1 α w₁ ^ 2 - 1 = 2 * w₁ ^ 2 - 1 := by
      rw [close2Phi1_eq_linear hle, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hden_eq, hphi]
    have hne1 : 2 * w₁ ^ 2 - 1 ≠ 0 := by linarith
    have hne2 : close2SlopeH (2 * w₁ ^ 2) ≠ 0 := (close2SlopeH_pos _).ne'
    field_simp [hne1, hne2]
  · rfl

lemma close2SlopeS_pos {α : ℝ} (hα : 0 < α) (w₁ : ℝ) : 0 < close2SlopeS α w₁ := by
  unfold close2SlopeS
  split_ifs with hle
  · exact div_pos (by norm_num) (close2SlopeH_pos _)
  · push Not at hle
    have hgt1 : 1 < 2 * w₁ ^ 2 := by linarith
    have hnum : 0 < 2 * (close2Phi1 α w₁ ^ 2 - 1) := by linarith [close2Phi1_sq_gt_one hα hgt1]
    have hden : 0 < 1 - 2 * Real.smoothTransition (1 - w₁ ^ 2) := by
      have hmul := close2SlopeH_mul_sub (2 * w₁ ^ 2)
      have harg : 1 - 2 * w₁ ^ 2 / 2 = 1 - w₁ ^ 2 := by ring
      rw [harg] at hmul
      have hpos := mul_pos (by linarith : 0 < 2 * w₁ ^ 2 - 1) (close2SlopeH_pos (2 * w₁ ^ 2))
      linarith
    exact div_pos hnum hden

lemma contDiff_close2SlopeS {α : ℝ} (hα : 0 < α) : ContDiff ℝ ∞ (close2SlopeS α) := by
  rw [contDiff_iff_contDiffAt]
  intro w₁
  by_cases hlt : 2 * w₁ ^ 2 < 1 + α
  · have hopen : IsOpen {t : ℝ | 2 * t ^ 2 < 1 + α} :=
      isOpen_lt (continuous_const.mul (continuous_id.pow 2)) continuous_const
    have hcd : ContDiff ℝ ∞ (fun t : ℝ => 2 / close2SlopeH (2 * t ^ 2)) :=
      contDiff_const.div (contDiff_close2SlopeH.comp (contDiff_const.mul (contDiff_id.pow 2)))
        fun t => (close2SlopeH_pos _).ne'
    refine hcd.contDiffAt.congr_of_eventuallyEq ?_
    exact Filter.mem_of_superset (hopen.mem_nhds hlt) fun t ht => close2SlopeS_eq_inner (le_of_lt ht)
  · push Not at hlt
    have hgt1 : 1 < 2 * w₁ ^ 2 := by linarith
    have hopen : IsOpen {t : ℝ | 1 < 2 * t ^ 2} :=
      isOpen_lt continuous_const (continuous_const.mul (continuous_id.pow 2))
    have hden_pos : 0 < 1 - 2 * Real.smoothTransition (1 - w₁ ^ 2) := by
      have hmul := close2SlopeH_mul_sub (2 * w₁ ^ 2)
      have harg : 1 - 2 * w₁ ^ 2 / 2 = 1 - w₁ ^ 2 := by ring
      rw [harg] at hmul
      have hpos := mul_pos (by linarith : 0 < 2 * w₁ ^ 2 - 1) (close2SlopeH_pos (2 * w₁ ^ 2))
      linarith
    have hnum_cd : ContDiff ℝ ∞ (fun t : ℝ => 2 * (close2Phi1 α t ^ 2 - 1)) :=
      contDiff_const.mul (((contDiff_close2Phi1 hα).pow 2).sub contDiff_const)
    have hden_cd : ContDiff ℝ ∞ (fun t : ℝ => 1 - 2 * Real.smoothTransition (1 - t ^ 2)) :=
      contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))))
    refine (hnum_cd.contDiffAt.div hden_cd.contDiffAt hden_pos.ne').congr_of_eventuallyEq ?_
    exact Filter.mem_of_superset (hopen.mem_nhds hgt1) fun t ht => close2SlopeS_eq_outer ht

/-- Pre-compression 2D `C^∞` diffeomorphism sending `w₁ = close2G0 w₀` EXACTLY to `z₁ = 1 - z₀²`
and `w₁ = -1/2` EXACTLY to `z₁ = z₀² - 1`! -/
def close2Psi2Pre (α : ℝ) (w : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![close2Phi1 α (w 0),
    (1 - close2Phi1 α (w 0) ^ 2) + close2SlopeS α (w 0) * (w 1 - close2G0 (w 0))]

lemma contDiff_close2Psi2Pre {α : ℝ} (hα : 0 < α) : ContDiff ℝ ∞ (close2Psi2Pre α) := by
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ (fun w : Euc 2 => w i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_close2Phi1 hα).comp (hp 0)
  · exact (contDiff_const.sub (((contDiff_close2Phi1 hα).comp (hp 0)).pow 2)).add
      (((contDiff_close2SlopeS hα).comp (hp 0)).mul ((hp 1).sub (contDiff_close2G0.comp (hp 0))))

lemma injective_close2Psi2Pre {α : ℝ} (hα : 0 < α) : Function.Injective (close2Psi2Pre α) := by
  intro u v hEq
  have h0 : close2Phi1 α (u 0) = close2Phi1 α (v 0) := by
    simpa [close2Psi2Pre] using congrArg (fun p : Euc 2 => p 0) hEq
  have hu0 : u 0 = v 0 := (strictMono_close2Phi1 hα).injective h0
  have h1 := congrArg (fun p : Euc 2 => p 1) hEq
  simp only [close2Psi2Pre, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, hu0] at h1
  have hmul : close2SlopeS α (v 0) * (u 1 - close2G0 (v 0)) =
      close2SlopeS α (v 0) * (v 1 - close2G0 (v 0)) := by linarith
  have hu1 : u 1 = v 1 := by
    have := mul_left_cancel₀ (close2SlopeS_pos hα (v 0)).ne' hmul
    linarith
  ext i; fin_cases i <;> assumption

lemma bijective_fderiv_close2Psi2Pre {α : ℝ} (hα : 0 < α) (w : Euc 2) :
    Function.Bijective (fderiv ℝ (close2Psi2Pre α) w) := by
  have hdiff := (contDiff_close2Psi2Pre hα).differentiable (by simp) w
  have hker : ∀ v : Euc 2, fderiv ℝ (close2Psi2Pre α) w v = 0 → v = 0 := by
    intro v hv
    have hfd0_1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp w hdiff.hasFDerivAt
    have hfd0_2 : HasFDerivAt (fun u : Euc 2 => close2Psi2Pre α u 0)
        (deriv (close2Phi1 α) (w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w := by
      have h1 := ((contDiff_close2Phi1 hα).differentiable (by simp) (w 0)).hasDerivAt
      exact h1.comp_hasFDerivAt w (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have h0eq := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) (hfd0_1.unique hfd0_2)
    have hv0_mul : deriv (close2Phi1 α) (w 0) * v 0 = 0 := by simpa [hv] using h0eq.symm
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hv0_mul).resolve_left (deriv_close2Phi1_pos hα (w 0)).ne'
    have hv_eq : v = v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single, hv0]
    have hline : HasDerivAt (fun t : ℝ => close2Psi2Pre α (w + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)
        (close2SlopeS α (w 0)) 0 := by
      have hEq : (fun t : ℝ => close2Psi2Pre α (w + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) =
          fun t => ((1 - close2Phi1 α (w 0) ^ 2) + close2SlopeS α (w 0) * (w 1 - close2G0 (w 0))) +
            close2SlopeS α (w 0) * t := by
        funext t
        have h0' : (w + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = w 0 := by simp [EuclideanSpace.single]
        have h1' : (w + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = w 1 + t := by simp [EuclideanSpace.single]
        simp only [close2Psi2Pre, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, h0', h1']
        ring
      rw [hEq]
      simpa using (hasDerivAt_const (0 : ℝ)
        ((1 - close2Phi1 α (w 0) ^ 2) + close2SlopeS α (w 0) * (w 1 - close2G0 (w 0)))).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul (close2SlopeS α (w 0)))
    have hline_arg : HasDerivAt (fun t : ℝ => w + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) w).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have h0_pt : w + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = w := by simp
    have hfd1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).comp w hdiff.hasFDerivAt
    rw [← h0_pt] at hfd1
    have hcomp := hfd1.comp_hasDerivAt (0 : ℝ) hline_arg
    rw [h0_pt] at hcomp
    have hder1 : (fderiv ℝ (close2Psi2Pre α) w (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 1 =
        close2SlopeS α (w 0) :=
      (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).unique hline
    have hv1_mul : v 1 * close2SlopeS α (w 0) = 0 := by
      have h := congrArg (fun p : Euc 2 => p 1) hv
      rw [hv_eq, map_smul] at h; simpa [hder1] using h
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hv1_mul).resolve_right (close2SlopeS_pos hα (w 0)).ne'
    ext i; fin_cases i <;> assumption
  have hinj : Function.Injective (fderiv ℝ (close2Psi2Pre α) w) := fun v₁ v₂ hEq =>
    sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, hEq, sub_self]))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Exact sheet characterizations for `close2Psi2Pre`! -/
lemma close2Psi2Pre_mem_sheetG_iff {α : ℝ} (hα : 0 < α) (w : Euc 2) :
    close2Psi2Pre α w 1 = 1 - close2Psi2Pre α w 0 ^ 2 ↔ w 1 = close2G0 (w 0) := by
  change (1 - close2Phi1 α (w 0) ^ 2) + close2SlopeS α (w 0) * (w 1 - close2G0 (w 0)) =
      1 - close2Phi1 α (w 0) ^ 2 ↔ w 1 = close2G0 (w 0)
  constructor
  · intro h
    have hmul : close2SlopeS α (w 0) * (w 1 - close2G0 (w 0)) = 0 := by linarith
    have hsub := (mul_eq_zero.mp hmul).resolve_left (close2SlopeS_pos hα (w 0)).ne'
    linarith
  · intro h; rw [h, sub_self, mul_zero, add_zero]

lemma close2Psi2Pre_mem_sheetF_iff {α : ℝ} (hα : 0 < α) (w : Euc 2) :
    close2Psi2Pre α w 1 = close2Psi2Pre α w 0 ^ 2 - 1 ↔ w 1 = -1 / 2 := by
  have hval_half : close2SlopeS α (w 0) * (-1 / 2 - close2G0 (w 0)) = 2 * (close2Phi1 α (w 0) ^ 2 - 1) := by
    have hsub : -1 / 2 - close2G0 (w 0) = 1 - 2 * Real.smoothTransition (1 - w 0 ^ 2) := by
      unfold close2G0; ring
    rw [hsub]
    by_cases hw : 2 * w 0 ^ 2 ≤ 1 + α
    · rw [close2SlopeS_eq_inner hw, close2Phi1_eq_linear hw, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hmul := close2SlopeH_mul_sub (2 * w 0 ^ 2)
      have harg : 1 - 2 * w 0 ^ 2 / 2 = 1 - w 0 ^ 2 := by ring
      rw [harg] at hmul
      have hEq : 1 - 2 * Real.smoothTransition (1 - w 0 ^ 2) = (2 * w 0 ^ 2 - 1) * close2SlopeH (2 * w 0 ^ 2) := by
        linarith
      rw [hEq]
      have hne := (close2SlopeH_pos (2 * w 0 ^ 2)).ne'
      field_simp [hne]
    · push Not at hw
      have hgt1 : 1 < 2 * w 0 ^ 2 := by linarith
      rw [close2SlopeS_eq_outer hgt1]
      have hden_pos : 0 < 1 - 2 * Real.smoothTransition (1 - w 0 ^ 2) := by
        have hmul := close2SlopeH_mul_sub (2 * w 0 ^ 2)
        have harg : 1 - 2 * w 0 ^ 2 / 2 = 1 - w 0 ^ 2 := by ring
        rw [harg] at hmul
        have hpos := mul_pos (by linarith : 0 < 2 * w 0 ^ 2 - 1) (close2SlopeH_pos (2 * w 0 ^ 2))
        linarith
      exact div_mul_cancel₀ _ hden_pos.ne'
  change (1 - close2Phi1 α (w 0) ^ 2) + close2SlopeS α (w 0) * (w 1 - close2G0 (w 0)) =
      close2Phi1 α (w 0) ^ 2 - 1 ↔ w 1 = -1 / 2
  constructor
  · intro h
    have h1 : close2SlopeS α (w 0) * (w 1 - close2G0 (w 0)) =
        close2SlopeS α (w 0) * (-1 / 2 - close2G0 (w 0)) := by linarith
    have h2 := mul_left_cancel₀ (close2SlopeS_pos hα (w 0)).ne' h1
    linarith
  · intro h; rw [h, hval_half]; ring

lemma close2Psi2Pre_zero {α : ℝ} (hα : 0 < α) : close2Psi2Pre α 0 = 0 := by
  ext i; fin_cases i
  · change close2Phi1 α 0 = 0; exact close2Phi1_zero hα
  · have hG0 : close2G0 0 = 1 / 2 := by
      unfold close2G0; rw [show (1 : ℝ) - 0 ^ 2 = 1 by ring, Real.smoothTransition.one_of_one_le le_rfl]; norm_num
    have hH0 : close2SlopeH 0 = 1 := by
      have h := close2SlopeH_mul_sub 0
      rw [show (1 : ℝ) - 0 / 2 = 1 by ring, Real.smoothTransition.one_of_one_le le_rfl] at h
      linarith
    have hS0 : close2SlopeS α 0 = 2 := by
      rw [close2SlopeS_eq_inner (by linarith), show 2 * (0 : ℝ) ^ 2 = 0 by ring, hH0]; norm_num
    change (1 - close2Phi1 α 0 ^ 2) + close2SlopeS α 0 * (0 - close2G0 0) = 0
    rw [close2Phi1_zero hα, hS0, hG0]; norm_num

lemma close2Psi2Pre_dp {α : ℝ} (hα : 0 < α) (s : Bool) :
    close2Psi2Pre α (WithLp.toLp 2 ![if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2), -1 / 2]) =
      WithLp.toLp 2 ![if s then (1 : ℝ) else -1, 0] := by
  set w : Euc 2 := WithLp.toLp 2 ![if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2), -1 / 2]
  have hw0 : close2Psi2Pre α w 0 = if s then 1 else -1 := by
    change close2Phi1 α (if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2)) = _
    cases s
    · simpa using close2Phi1_neg_dp hα
    · simpa using close2Phi1_pos_dp hα
  have hw1 : close2Psi2Pre α w 1 = 0 := by
    have hF := (close2Psi2Pre_mem_sheetF_iff hα w).mpr rfl
    rw [hw0] at hF
    cases s <;> norm_num at hF <;> exact hF
  ext i; fin_cases i <;> [exact hw0; exact hw1]

/-- For `‖w‖ ≤ 1/8` (the inner half of the collar), `close2Psi2Pre α w` stays strictly inside
`parabLensInt2D`: `|z₀| < 1` and `z₀² - 1 < z₁ < 1 - z₀²`. -/
lemma close2Psi2Pre_inner_mem_intLens {α : ℝ} (hα : 0 < α) {w : Euc 2} (hw : ‖w‖ ≤ 1 / 8) :
    |close2Psi2Pre α w 0| < 1 ∧
      close2Psi2Pre α w 0 ^ 2 - 1 < close2Psi2Pre α w 1 ∧
      close2Psi2Pre α w 1 < 1 - close2Psi2Pre α w 0 ^ 2 := by
  have hsq : w 0 ^ 2 + w 1 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have h1 : ‖w‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [norm_nonneg w]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hw0_sq : w 0 ^ 2 ≤ 1 / 64 := by nlinarith [sq_nonneg (w 1)]
  have hw1_abs : |w 1| ≤ 1 / 8 := by
    have : w 1 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_nonneg (w 0)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (w 1)]
  have hG0 : 3 / 10 ≤ close2G0 (w 0) := by
    unfold close2G0
    have hst := smoothTransition_ge_nine_tenths (by linarith : (4 / 5 : ℝ) ≤ 1 - w 0 ^ 2)
    linarith
  have hphi : close2Phi1 α (w 0) = Real.sqrt 2 * w 0 := close2Phi1_eq_linear (by linarith)
  have hphi_sq : close2Phi1 α (w 0) ^ 2 = 2 * w 0 ^ 2 := by
    rw [hphi, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hS_pos : 0 < close2SlopeS α (w 0) := close2SlopeS_pos hα (w 0)
  have hz0_abs : |close2Psi2Pre α w 0| < 1 := by
    change |close2Phi1 α (w 0)| < 1
    have : |close2Phi1 α (w 0)| ^ 2 < 1 := by rw [sq_abs, hphi_sq]; linarith
    nlinarith [abs_nonneg (close2Phi1 α (w 0))]
  have hlo : close2Psi2Pre α w 0 ^ 2 - 1 < close2Psi2Pre α w 1 := by
    have hF := (close2Psi2Pre_mem_sheetF_iff hα (WithLp.toLp 2 ![w 0, -1 / 2])).mpr rfl
    change (1 - close2Phi1 α (w 0) ^ 2) + close2SlopeS α (w 0) * (-1 / 2 - close2G0 (w 0)) =
        close2Phi1 α (w 0) ^ 2 - 1 at hF
    change close2Phi1 α (w 0) ^ 2 - 1 <
        (1 - close2Phi1 α (w 0) ^ 2) + close2SlopeS α (w 0) * (w 1 - close2G0 (w 0))
    have hw1_gt : -1 / 2 < w 1 := by linarith [(abs_le.mp hw1_abs).1]
    nlinarith
  have hhi : close2Psi2Pre α w 1 < 1 - close2Psi2Pre α w 0 ^ 2 := by
    change (1 - close2Phi1 α (w 0) ^ 2) + close2SlopeS α (w 0) * (w 1 - close2G0 (w 0)) <
        1 - close2Phi1 α (w 0) ^ 2
    have hw1_lt : w 1 < close2G0 (w 0) := by linarith [(abs_le.mp hw1_abs).2]
    nlinarith
  exact ⟨hz0_abs, hlo, hhi⟩

end SlopeAndPhi1

/-! ## Section 2: Vertical Outer Compression `close2OuterCompress` & Inner Parabolic Push `close2InnerPush` -/

section OuterAndInnerCompression

/-- Vertical outer compression `close2OuterCompress α₂`: fixes `{z₁² ≤ (1 - z₀²)² + α₂}`
(containing `parabLens2D`, `parabSheetF₂`, and `parabSheetG₂` identically!) and maps all of `Euc 2`
into `{z₁² < (1 - z₀²)² + 3 * α₂}`! -/
def close2OuterCompress1 (α₂ z₀ z₁ : ℝ) : ℝ :=
  if z₁ ^ 2 ≤ (1 - z₀ ^ 2) ^ 2 + α₂ then z₁
  else (if 0 ≤ z₁ then 1 else -1) * Real.sqrt ((1 - z₀ ^ 2) ^ 2 + close2FComp α₂ (z₁ ^ 2 - (1 - z₀ ^ 2) ^ 2))

def close2OuterCompress (α₂ : ℝ) (z : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![z 0, close2OuterCompress1 α₂ (z 0) (z 1)]

lemma close2OuterCompress1_eq_self {α₂ z₀ z₁ : ℝ} (hz : z₁ ^ 2 ≤ (1 - z₀ ^ 2) ^ 2 + α₂) :
    close2OuterCompress1 α₂ z₀ z₁ = z₁ := by
  simp [close2OuterCompress1, hz]

lemma close2OuterCompress1_eq_pos {α₂ z₀ z₁ : ℝ} (hz0 : 0 < z₁)
    (hz : (1 - z₀ ^ 2) ^ 2 + α₂ / 2 < z₁ ^ 2) :
    close2OuterCompress1 α₂ z₀ z₁ =
      Real.sqrt ((1 - z₀ ^ 2) ^ 2 + close2FComp α₂ (z₁ ^ 2 - (1 - z₀ ^ 2) ^ 2)) := by
  unfold close2OuterCompress1
  split_ifs with hle hge
  · rw [close2FComp_eq_self (by linarith), add_sub_cancel, Real.sqrt_sq hz0.le]
  · simp
  · exfalso; linarith

lemma close2OuterCompress1_eq_neg {α₂ z₀ z₁ : ℝ} (hz0 : z₁ < 0)
    (hz : (1 - z₀ ^ 2) ^ 2 + α₂ / 2 < z₁ ^ 2) :
    close2OuterCompress1 α₂ z₀ z₁ =
      -Real.sqrt ((1 - z₀ ^ 2) ^ 2 + close2FComp α₂ (z₁ ^ 2 - (1 - z₀ ^ 2) ^ 2)) := by
  unfold close2OuterCompress1
  split_ifs with hle hge
  · rw [close2FComp_eq_self (by linarith), add_sub_cancel, ← neg_sq z₁, Real.sqrt_sq (by linarith)]
    ring
  · exfalso; linarith
  · simp

lemma contDiff_close2OuterCompress1 {α₂ : ℝ} (hα₂ : 0 < α₂) :
    ContDiff ℝ ∞ (fun z : Euc 2 => close2OuterCompress1 α₂ (z 0) (z 1)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ (fun u : Euc 2 => u i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  by_cases hlt : z 1 ^ 2 < (1 - z 0 ^ 2) ^ 2 + α₂
  · have hopen : IsOpen {u : Euc 2 | u 1 ^ 2 < (1 - u 0 ^ 2) ^ 2 + α₂} :=
      isOpen_lt ((hp 1).continuous.pow 2) (((continuous_const.sub ((hp 0).continuous.pow 2)).pow 2).add continuous_const)
    refine (hp 1).contDiffAt.congr_of_eventuallyEq ?_
    exact Filter.mem_of_superset (hopen.mem_nhds hlt) fun u hu => close2OuterCompress1_eq_self (le_of_lt hu)
  · push Not at hlt
    have hgt : (1 - z 0 ^ 2) ^ 2 + α₂ / 2 < z 1 ^ 2 := by linarith
    have hne0 : z 1 ≠ 0 := by intro h0; rw [h0] at hgt; nlinarith [sq_nonneg (1 - z 0 ^ 2)]
    have hrad_pos : 0 < (1 - z 0 ^ 2) ^ 2 + close2FComp α₂ (z 1 ^ 2 - (1 - z 0 ^ 2) ^ 2) := by
      have := close2FComp_ge_of_ge hα₂ (by linarith : α₂ ≤ z 1 ^ 2 - (1 - z 0 ^ 2) ^ 2)
      nlinarith [sq_nonneg (1 - z 0 ^ 2)]
    have hrad_cd : ContDiff ℝ ∞
        (fun u : Euc 2 => (1 - u 0 ^ 2) ^ 2 + close2FComp α₂ (u 1 ^ 2 - (1 - u 0 ^ 2) ^ 2)) :=
      ((contDiff_const.sub ((hp 0).pow 2)).pow 2).add
        ((contDiff_close2FComp hα₂).comp (((hp 1).pow 2).sub ((contDiff_const.sub ((hp 0).pow 2)).pow 2)))
    have hsqrt_cd := hrad_cd.contDiffAt (x := z) |>.sqrt hrad_pos.ne'
    have hopen : IsOpen {u : Euc 2 | (1 - u 0 ^ 2) ^ 2 + α₂ / 2 < u 1 ^ 2} :=
      isOpen_lt (((continuous_const.sub ((hp 0).continuous.pow 2)).pow 2).add continuous_const)
        ((hp 1).continuous.pow 2)
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · have hopen_neg : IsOpen {u : Euc 2 | u 1 < 0} := isOpen_lt (hp 1).continuous continuous_const
      refine hsqrt_cd.neg.congr_of_eventuallyEq ?_
      exact Filter.mem_of_superset ((hopen_neg.inter hopen).mem_nhds ⟨hneg, hgt⟩) fun u hu =>
        close2OuterCompress1_eq_neg hu.1 hu.2
    · have hopen_pos : IsOpen {u : Euc 2 | 0 < u 1} := isOpen_lt continuous_const (hp 1).continuous
      refine hsqrt_cd.congr_of_eventuallyEq ?_
      exact Filter.mem_of_superset ((hopen_pos.inter hopen).mem_nhds ⟨hpos, hgt⟩) fun u hu =>
        close2OuterCompress1_eq_pos hu.1 hu.2

lemma contDiff_close2OuterCompress {α₂ : ℝ} (hα₂ : 0 < α₂) :
    ContDiff ℝ ∞ (close2OuterCompress α₂) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact contDiff_close2OuterCompress1 hα₂

lemma deriv_close2OuterCompress1_pos {α₂ : ℝ} (hα₂ : 0 < α₂) (z₀ z₁ : ℝ) :
    0 < deriv (close2OuterCompress1 α₂ z₀) z₁ := by
  set B := (1 - z₀ ^ 2) ^ 2
  by_cases hlt : z₁ ^ 2 < B + α₂
  · have hopen : IsOpen {t : ℝ | t ^ 2 < B + α₂} := isOpen_lt (continuous_id.pow 2) continuous_const
    have hev : close2OuterCompress1 α₂ z₀ =ᶠ[𝓝 z₁] id :=
      Filter.mem_of_superset (hopen.mem_nhds hlt) fun t ht => close2OuterCompress1_eq_self (le_of_lt ht)
    rw [hev.deriv_eq]; simp
  · push Not at hlt
    have hgt : B + α₂ / 2 < z₁ ^ 2 := by linarith
    have hne0 : z₁ ≠ 0 := by intro h0; rw [h0] at hgt; nlinarith [sq_nonneg (1 - z₀ ^ 2)]
    have hrad_pos : 0 < B + close2FComp α₂ (z₁ ^ 2 - B) := by
      have := close2FComp_ge_of_ge hα₂ (by linarith : α₂ ≤ z₁ ^ 2 - B)
      nlinarith [sq_nonneg (1 - z₀ ^ 2)]
    have hopen : IsOpen {t : ℝ | B + α₂ / 2 < t ^ 2} := isOpen_lt continuous_const (continuous_id.pow 2)
    have hd_inner : HasDerivAt (fun t : ℝ => B + close2FComp α₂ (t ^ 2 - B))
        (deriv (close2FComp α₂) (z₁ ^ 2 - B) * (2 * z₁)) z₁ := by
      have h1 := ((contDiff_close2FComp hα₂).differentiable (by simp) (z₁ ^ 2 - B)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - B) (2 * z₁) z₁ := by
        simpa using (hasDerivAt_pow 2 z₁).sub_const B
      simpa using (hasDerivAt_const z₁ B).fun_add (h1.comp z₁ h2)
    have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (B + close2FComp α₂ (t ^ 2 - B)))
        ((deriv (close2FComp α₂) (z₁ ^ 2 - B) * (2 * z₁)) /
          (2 * Real.sqrt (B + close2FComp α₂ (z₁ ^ 2 - B)))) z₁ :=
      hd_inner.sqrt hrad_pos.ne'
    have hdf_pos := deriv_close2FComp_pos hα₂ (z₁ ^ 2 - B)
    have hsq_pos := Real.sqrt_pos.mpr hrad_pos
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · have hev : close2OuterCompress1 α₂ z₀ =ᶠ[𝓝 z₁] fun t => -Real.sqrt (B + close2FComp α₂ (t ^ 2 - B)) :=
        Filter.mem_of_superset ((isOpen_Iio.inter hopen).mem_nhds ⟨hneg, hgt⟩) fun t ht =>
          close2OuterCompress1_eq_neg ht.1 ht.2
      rw [hev.deriv_eq, hd_sqrt.fun_neg.deriv, ← neg_div]
      exact div_pos (by nlinarith) (by positivity)
    · have hev : close2OuterCompress1 α₂ z₀ =ᶠ[𝓝 z₁] fun t => Real.sqrt (B + close2FComp α₂ (t ^ 2 - B)) :=
        Filter.mem_of_superset ((isOpen_Ioi.inter hopen).mem_nhds ⟨hpos, hgt⟩) fun t ht =>
          close2OuterCompress1_eq_pos ht.1 ht.2
      rw [hev.deriv_eq, hd_sqrt.deriv]
      exact div_pos (by nlinarith) (by positivity)

lemma injective_close2OuterCompress {α₂ : ℝ} (hα₂ : 0 < α₂) :
    Function.Injective (close2OuterCompress α₂) := by
  intro u v hEq
  have h0 : u 0 = v 0 := by simpa [close2OuterCompress] using congrArg (fun p : Euc 2 => p 0) hEq
  have h1 : close2OuterCompress1 α₂ (v 0) (u 1) = close2OuterCompress1 α₂ (v 0) (v 1) := by
    have := congrArg (fun p : Euc 2 => p 1) hEq
    simpa [close2OuterCompress, h0] using this
  have hu1 := (strictMono_of_deriv_pos (deriv_close2OuterCompress1_pos hα₂ (v 0))).injective h1
  ext i; fin_cases i <;> assumption

lemma bijective_fderiv_close2OuterCompress {α₂ : ℝ} (hα₂ : 0 < α₂) (z : Euc 2) :
    Function.Bijective (fderiv ℝ (close2OuterCompress α₂) z) := by
  have hdiff := (contDiff_close2OuterCompress hα₂).differentiable (by simp) z
  have hker : ∀ v : Euc 2, fderiv ℝ (close2OuterCompress α₂) z v = 0 → v = 0 := by
    intro v hv
    have hfd0_1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp z hdiff.hasFDerivAt
    have hfd0_2 : HasFDerivAt (fun u : Euc 2 => close2OuterCompress α₂ u 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hv0 : v 0 = 0 := by
      have := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) (hfd0_1.unique hfd0_2)
      simpa [hv] using this.symm
    have hv_eq : v = v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single, hv0]
    have hline : HasDerivAt (fun t : ℝ => close2OuterCompress α₂ (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)
        (deriv (close2OuterCompress1 α₂ (z 0)) (z 1)) 0 := by
      have hEq : (fun t : ℝ => close2OuterCompress α₂ (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) =
          fun t => close2OuterCompress1 α₂ (z 0) (z 1 + t) := by
        funext t
        have h0' : (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = z 0 := by simp [EuclideanSpace.single]
        have h1' : (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = z 1 + t := by simp [EuclideanSpace.single]
        simp [close2OuterCompress, h0', h1']
      rw [hEq]
      have hd1 : DifferentiableAt ℝ (close2OuterCompress1 α₂ (z 0)) (z 1) := by
        have hline_cd : ContDiff ℝ ∞ (fun t : ℝ => (WithLp.toLp 2 ![z 0, t] : Euc 2)) :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
            fin_cases i
            · exact contDiff_const
            · exact contDiff_id)
        have hcomp := (contDiff_close2OuterCompress1 hα₂).comp hline_cd
        exact hcomp.differentiable (by simp) (z 1)
      have h0eq : z 1 + (0 : ℝ) = z 1 := add_zero _
      have hd1' : HasDerivAt (close2OuterCompress1 α₂ (z 0))
          (deriv (close2OuterCompress1 α₂ (z 0)) (z 1)) (z 1 + (0 : ℝ)) := by
        rw [h0eq]; exact hd1.hasDerivAt
      rw [show deriv (close2OuterCompress1 α₂ (z 0)) (z 1) =
          deriv (close2OuterCompress1 α₂ (z 0)) (z 1) * (0 + 1) by ring]
      exact hd1'.comp (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (z 1)).fun_add (hasDerivAt_id (0 : ℝ)))
    have hline_arg : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) z).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have h0_pt : z + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = z := by simp
    have hfd1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).comp z hdiff.hasFDerivAt
    rw [← h0_pt] at hfd1
    have hcomp := hfd1.comp_hasDerivAt (0 : ℝ) hline_arg
    rw [h0_pt] at hcomp
    have hder1 : (fderiv ℝ (close2OuterCompress α₂) z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 1 =
        deriv (close2OuterCompress1 α₂ (z 0)) (z 1) :=
      (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).unique hline
    have hv1_mul : v 1 * deriv (close2OuterCompress1 α₂ (z 0)) (z 1) = 0 := by
      have h := congrArg (fun p : Euc 2 => p 1) hv
      rw [hv_eq, map_smul] at h; simpa [hder1] using h
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hv1_mul).resolve_right (deriv_close2OuterCompress1_pos hα₂ (z 0) (z 1)).ne'
    ext i; fin_cases i <;> assumption
  have hinj : Function.Injective (fderiv ℝ (close2OuterCompress α₂) z) := fun v₁ v₂ hEq =>
    sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, hEq, sub_self]))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma close2OuterCompress_eq_self_of_le {α₂ : ℝ} {z : Euc 2}
    (hz : z 1 ^ 2 ≤ (1 - z 0 ^ 2) ^ 2 + α₂) :
    close2OuterCompress α₂ z = z := by
  ext i; fin_cases i
  · rfl
  · exact close2OuterCompress1_eq_self hz

lemma close2OuterCompress_sq_lt {α₂ : ℝ} (hα₂ : 0 < α₂) (z : Euc 2) :
    close2OuterCompress α₂ z 1 ^ 2 < (1 - close2OuterCompress α₂ z 0 ^ 2) ^ 2 + 3 * α₂ := by
  change close2OuterCompress1 α₂ (z 0) (z 1) ^ 2 < (1 - z 0 ^ 2) ^ 2 + 3 * α₂
  unfold close2OuterCompress1
  split_ifs with hle hge
  · linarith
  · have hge_f := close2FComp_ge_of_ge hα₂ (by linarith : α₂ ≤ z 1 ^ 2 - (1 - z 0 ^ 2) ^ 2)
    rw [one_mul, Real.sq_sqrt (by nlinarith [sq_nonneg (1 - z 0 ^ 2)])]
    linarith [close2FComp_lt_three hα₂ (z 1 ^ 2 - (1 - z 0 ^ 2) ^ 2)]
  · have hge_f := close2FComp_ge_of_ge hα₂ (by linarith : α₂ ≤ z 1 ^ 2 - (1 - z 0 ^ 2) ^ 2)
    rw [mul_pow, neg_one_sq, one_mul, Real.sq_sqrt (by nlinarith [sq_nonneg (1 - z 0 ^ 2)])]
    linarith [close2FComp_lt_three hα₂ (z 1 ^ 2 - (1 - z 0 ^ 2) ^ 2)]

/-- Smooth parabolic-homogeneous gauge `t*(δ₀, z)` (`0 < δ₀ < 1/4`):
`t*(δ₀, (λ z₀, λ² z₁)) = λ² t*(δ₀, (z₀, z₁))`, `C^∞` on `Euc 2 \ {0}`, with
`{t* = 1} = {z₀² + √(z₁² + δ₀²) = 1 - δ₀} ⊂ parabLensInt2D`! -/
def close2TStar (δ₀ : ℝ) (z : Euc 2) : ℝ :=
  ((1 - δ₀) * z 0 ^ 2 + Real.sqrt (δ₀ ^ 2 * z 0 ^ 4 + (1 - 2 * δ₀) * z 1 ^ 2)) / (1 - 2 * δ₀)

lemma close2TStar_nonneg {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 4) (z : Euc 2) :
    0 ≤ close2TStar δ₀ z := by
  unfold close2TStar
  exact div_nonneg (add_nonneg (by nlinarith [sq_nonneg (z 0)]) (Real.sqrt_nonneg _)) (by linarith)

lemma close2TStar_pos_of_ne_zero {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 4)
    {z : Euc 2} (hz : z ≠ 0) : 0 < close2TStar δ₀ z := by
  have hrad : 0 < δ₀ ^ 2 * z 0 ^ 4 + (1 - 2 * δ₀) * z 1 ^ 2 := by
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hz (by ext i; fin_cases i <;> simp [hall.1, hall.2])
    rcases hne with h0 | h1
    · have : 0 < z 0 ^ 4 := by positivity
      nlinarith [sq_pos_of_pos hδ0, sq_nonneg (z 1)]
    · have : 0 < z 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (z 0 ^ 2), sq_nonneg δ₀]
  unfold close2TStar
  exact div_pos (add_pos_of_nonneg_of_pos (by nlinarith [sq_nonneg (z 0)]) (Real.sqrt_pos.mpr hrad)) (by linarith)

lemma close2TStar_zero {δ₀ : ℝ} : close2TStar δ₀ 0 = 0 := by
  unfold close2TStar; simp

lemma close2TStar_parab_homog {δ₀ lam : ℝ} (hlam : 0 < lam) (z : Euc 2) :
    close2TStar δ₀ (WithLp.toLp 2 ![Real.sqrt lam * z 0, lam * z 1]) = lam * close2TStar δ₀ z := by
  unfold close2TStar
  simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0sq : (Real.sqrt lam * z 0) ^ 2 = lam * z 0 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam.le]
  have h04 : (Real.sqrt lam * z 0) ^ 4 = lam ^ 2 * z 0 ^ 4 := by
    calc (Real.sqrt lam * z 0) ^ 4 = ((Real.sqrt lam * z 0) ^ 2) ^ 2 := by ring
      _ = (lam * z 0 ^ 2) ^ 2 := by rw [h0sq]
      _ = lam ^ 2 * z 0 ^ 4 := by ring
  rw [h0sq, h04]
  have hrad : δ₀ ^ 2 * (lam ^ 2 * z 0 ^ 4) + (1 - 2 * δ₀) * (lam * z 1) ^ 2 =
      lam ^ 2 * (δ₀ ^ 2 * z 0 ^ 4 + (1 - 2 * δ₀) * z 1 ^ 2) := by ring
  rw [hrad, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  ring

lemma close2TStar_ge_parabRadius {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 4) (z : Euc 2) :
    z 0 ^ 2 + |z 1| ≤ close2TStar δ₀ z := by
  unfold close2TStar
  rw [le_div_iff₀ (by linarith : 0 < 1 - 2 * δ₀)]
  have hrad_nn : 0 ≤ δ₀ ^ 2 * z 0 ^ 4 + (1 - 2 * δ₀) * z 1 ^ 2 := by nlinarith [sq_nonneg (z 0 ^ 2), sq_nonneg (z 1)]
  by_cases hneg : (1 - 2 * δ₀) * |z 1| - δ₀ * z 0 ^ 2 ≤ 0
  · linarith [Real.sqrt_nonneg (δ₀ ^ 2 * z 0 ^ 4 + (1 - 2 * δ₀) * z 1 ^ 2)]
  · push Not at hneg
    have hsq : ((1 - 2 * δ₀) * |z 1| - δ₀ * z 0 ^ 2) ^ 2 ≤
        δ₀ ^ 2 * z 0 ^ 4 + (1 - 2 * δ₀) * z 1 ^ 2 := by
      have h1 : (1 - 2 * δ₀) ^ 2 * z 1 ^ 2 ≤ (1 - 2 * δ₀) * z 1 ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have h2 : 0 ≤ 2 * δ₀ * (1 - 2 * δ₀) * z 0 ^ 2 * |z 1| := by
        have h12 : 0 < 1 - 2 * δ₀ := by linarith
        positivity
      have habs : |z 1| ^ 2 = z 1 ^ 2 := sq_abs (z 1)
      nlinarith
    have hle : (1 - 2 * δ₀) * |z 1| - δ₀ * z 0 ^ 2 ≤
        Real.sqrt (δ₀ ^ 2 * z 0 ^ 4 + (1 - 2 * δ₀) * z 1 ^ 2) := by
      rw [← Real.sqrt_sq hneg.le]
      exact Real.sqrt_le_sqrt hsq
    linarith
lemma close2TStar_gt_one_of_parabRadius_ge_one {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 4)
    {z : Euc 2} (hz : 1 ≤ z 0 ^ 2 + |z 1|) : 1 < close2TStar δ₀ z := by
  unfold close2TStar
  rw [one_lt_div (by linarith : 0 < 1 - 2 * δ₀)]
  -- Need `1 - 2 δ₀ - (1 - δ₀) z₀² < √(δ₀² z₀⁴ + (1 - 2 δ₀) z₁²)`:
  by_cases hneg : 1 - 2 * δ₀ - (1 - δ₀) * z 0 ^ 2 < 0
  · linarith [Real.sqrt_nonneg (δ₀ ^ 2 * z 0 ^ 4 + (1 - 2 * δ₀) * z 1 ^ 2)]
  · push Not at hneg
    have hsq : (1 - 2 * δ₀ - (1 - δ₀) * z 0 ^ 2) ^ 2 <
        δ₀ ^ 2 * z 0 ^ 4 + (1 - 2 * δ₀) * z 1 ^ 2 := by
      have hz1 : 1 - z 0 ^ 2 ≤ |z 1| := by linarith
      have hz0_le : z 0 ^ 2 ≤ 1 := by nlinarith [abs_nonneg (z 1)]
      have hz1sq : (1 - z 0 ^ 2) ^ 2 ≤ z 1 ^ 2 := by
        rw [← sq_abs (z 1)]; nlinarith [abs_nonneg (z 1)]
      have hlt1 : z 0 ^ 2 < 1 := by nlinarith
      have hid : (δ₀ ^ 2 * z 0 ^ 4 + (1 - 2 * δ₀) * (1 - z 0 ^ 2) ^ 2) -
          (1 - 2 * δ₀ - (1 - δ₀) * z 0 ^ 2) ^ 2 =
          2 * δ₀ * (1 - 2 * δ₀) * (1 - z 0 ^ 2) := by ring
      have hpos_rhs : 0 < 2 * δ₀ * (1 - 2 * δ₀) * (1 - z 0 ^ 2) := by
        have h1 : 0 < 1 - 2 * δ₀ := by linarith
        have h2 : 0 < 1 - z 0 ^ 2 := by linarith
        positivity
      nlinarith
    have hlt_sq := Real.lt_sqrt_of_sq_lt hsq
    linarith

lemma close2TStar_lt_one_imp_intLens {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 4)
    {z : Euc 2} (hz : close2TStar δ₀ z < 1) :
    |z 0| < 1 ∧ z 0 ^ 2 - 1 < z 1 ∧ z 1 < 1 - z 0 ^ 2 := by
  have hR : z 0 ^ 2 + |z 1| < 1 := by
    by_contra hge; push Not at hge
    linarith [close2TStar_gt_one_of_parabRadius_ge_one hδ0 hδ1 hge]
  have hz0 : |z 0| < 1 := by
    have : |z 0| ^ 2 < 1 := by rw [sq_abs]; linarith [abs_nonneg (z 1)]
    nlinarith [abs_nonneg (z 0)]
  have hz1 : |z 1| < 1 - z 0 ^ 2 := by linarith
  exact ⟨hz0, by linarith [(abs_lt.mp hz1).1], by linarith [(abs_lt.mp hz1).2]⟩

lemma contDiffAt_close2TStar {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 4)
    {z : Euc 2} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (close2TStar δ₀) z := by
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ (fun u : Euc 2 => u i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hrad_pos : 0 < δ₀ ^ 2 * z 0 ^ 4 + (1 - 2 * δ₀) * z 1 ^ 2 := by
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hz (by ext i; fin_cases i <;> simp [hall.1, hall.2])
    rcases hne with h0 | h1
    · have : 0 < z 0 ^ 4 := by positivity
      nlinarith [sq_pos_of_pos hδ0, sq_nonneg (z 1)]
    · have : 0 < z 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (z 0 ^ 2), sq_nonneg δ₀]
  have hrad : ContDiff ℝ ∞ (fun u : Euc 2 => δ₀ ^ 2 * u 0 ^ 4 + (1 - 2 * δ₀) * u 1 ^ 2) :=
    (contDiff_const.mul ((hp 0).pow 4)).add (contDiff_const.mul ((hp 1).pow 2))
  unfold close2TStar
  exact (((contDiff_const.mul ((hp 0).pow 2)).contDiffAt).add
    (hrad.contDiffAt.sqrt hrad_pos.ne')).div_const (1 - 2 * δ₀)

lemma continuous_close2TStar (δ₀ : ℝ) : Continuous (close2TStar δ₀) := by
  unfold close2TStar
  have hp : ∀ i : Fin 2, Continuous (fun u : Euc 2 => u i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact ((continuous_const.mul ((hp 0).pow 2)).add
    (Real.continuous_sqrt.comp ((continuous_const.mul ((hp 0).pow 4)).add
      (continuous_const.mul ((hp 1).pow 2))))).div_const (1 - 2 * δ₀)

/-- Smooth positive bump supported strictly inside `(t₁, t₂)` (`0 < t₁ < t₂ < 1`). -/
def close2InnerBump (t₁ t₂ s : ℝ) : ℝ :=
  Real.smoothTransition ((s - t₁) / ((t₁ + t₂) / 2 - t₁)) *
    Real.smoothTransition ((t₂ - s) / (t₂ - (t₁ + t₂) / 2))

lemma contDiff_close2InnerBump (t₁ t₂ : ℝ) : ContDiff ℝ ∞ (close2InnerBump t₁ t₂) := by
  unfold close2InnerBump
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

lemma close2InnerBump_nonneg (t₁ t₂ s : ℝ) : 0 ≤ close2InnerBump t₁ t₂ s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma close2InnerBump_zero_of_le {t₁ t₂ s : ℝ} (ht : t₁ < t₂) (hs : s ≤ t₁) :
    close2InnerBump t₁ t₂ s = 0 := by
  unfold close2InnerBump
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]

lemma close2InnerBump_zero_of_ge {t₁ t₂ s : ℝ} (ht : t₁ < t₂) (hs : t₂ ≤ s) :
    close2InnerBump t₁ t₂ s = 0 := by
  unfold close2InnerBump
  rw [Real.smoothTransition.zero_of_nonpos (x := (t₂ - s) / (t₂ - (t₁ + t₂) / 2))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

lemma close2InnerBump_integral_pos {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    0 < ∫ s in t₁..t₂, close2InnerBump t₁ t₂ s := by
  have hmid_pos : 0 < close2InnerBump t₁ t₂ ((t₁ + t₂) / 2) := by
    unfold close2InnerBump
    have h1 : ((t₁ + t₂) / 2 - t₁) / ((t₁ + t₂) / 2 - t₁) = 1 := div_self (by linarith)
    have h2 : (t₂ - (t₁ + t₂) / 2) / (t₂ - (t₁ + t₂) / 2) = 1 := div_self (by linarith)
    rw [h1, h2, Real.smoothTransition.one_of_one_le le_rfl]; norm_num
  exact intervalIntegral.integral_pos ht (contDiff_close2InnerBump t₁ t₂).continuous.continuousOn
    (fun s _ => close2InnerBump_nonneg t₁ t₂ s) ⟨(t₁ + t₂) / 2, ⟨by linarith, by linarith⟩, hmid_pos⟩

/-- Base ramp density `d₀(ε_in, s)` equal to `ε_in / 2` on `s ≤ 1 - ε_in / 2` and `1` on `s ≥ 1`. -/
def close2InnerBaseD (ε_in s : ℝ) : ℝ :=
  ε_in / 2 + (1 - ε_in / 2) * Real.smoothTransition ((s - (1 - ε_in / 2)) / (ε_in / 2))

lemma contDiff_close2InnerBaseD (ε_in : ℝ) : ContDiff ℝ ∞ (close2InnerBaseD ε_in) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)))

lemma close2InnerBaseD_bounds {ε_in : ℝ} (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) (s : ℝ) :
    ε_in / 2 ≤ close2InnerBaseD ε_in s ∧ close2InnerBaseD ε_in s ≤ 1 := by
  unfold close2InnerBaseD
  have h0 := Real.smoothTransition.nonneg ((s - (1 - ε_in / 2)) / (ε_in / 2))
  have h1 := Real.smoothTransition.le_one ((s - (1 - ε_in / 2)) / (ε_in / 2))
  constructor <;> nlinarith

lemma close2InnerBaseD_eq_lo {ε_in s : ℝ} (hε0 : 0 < ε_in) (hs : s ≤ 1 - ε_in / 2) :
    close2InnerBaseD ε_in s = ε_in / 2 := by
  unfold close2InnerBaseD
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]; ring

lemma close2InnerBaseD_eq_one {ε_in s : ℝ} (hε0 : 0 < ε_in) (hs : 1 ≤ s) :
    close2InnerBaseD ε_in s = 1 := by
  unfold close2InnerBaseD
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))]; ring

/-- Full `C^∞` positive inner-push density `d(t₁, t₂, ε_in, s)` with `∫₀¹ d = 1`. -/
def close2InnerDensity (t₁ t₂ ε_in s : ℝ) : ℝ :=
  close2InnerBaseD ε_in s +
    ((1 - ∫ u in (0 : ℝ)..1, close2InnerBaseD ε_in u) / (∫ u in t₁..t₂, close2InnerBump t₁ t₂ u)) *
      close2InnerBump t₁ t₂ s

lemma close2InnerBaseD_integral_lt_one {ε_in : ℝ} (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) :
    ∫ u in (0 : ℝ)..1, close2InnerBaseD ε_in u ≤ ε_in := by
  have hcont := (contDiff_close2InnerBaseD ε_in).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 - ε_in / 2)) (hcont.intervalIntegrable (1 - ε_in / 2) 1)]
  have hI1 : ∫ u in (0 : ℝ)..(1 - ε_in / 2), close2InnerBaseD ε_in u ≤ ε_in / 2 := by
    have hle : ∫ u in (0 : ℝ)..(1 - ε_in / 2), close2InnerBaseD ε_in u ≤
        ∫ _ in (0 : ℝ)..(1 - ε_in / 2), (ε_in / 2) :=
      intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
        intervalIntegrable_const fun u hu => (close2InnerBaseD_eq_lo hε0 hu.2).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    nlinarith
  have hI2 : ∫ u in (1 - ε_in / 2)..1, close2InnerBaseD ε_in u ≤ ε_in / 2 := by
    have hle : ∫ u in (1 - ε_in / 2)..1, close2InnerBaseD ε_in u ≤
        ∫ _ in (1 - ε_in / 2)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
        intervalIntegrable_const fun u _ => (close2InnerBaseD_bounds hε0 hε1 u).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  linarith

lemma close2InnerDensity_ge {t₁ t₂ ε_in : ℝ} (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) (s : ℝ) :
    ε_in / 2 ≤ close2InnerDensity t₁ t₂ ε_in s := by
  unfold close2InnerDensity
  have hI_base := close2InnerBaseD_integral_lt_one hε0 hε1
  have hI_bump := close2InnerBump_integral_pos ht12
  have hc : 0 ≤ (1 - ∫ u in (0 : ℝ)..1, close2InnerBaseD ε_in u) /
      (∫ u in t₁..t₂, close2InnerBump t₁ t₂ u) := div_nonneg (by linarith) hI_bump.le
  have h1 := (close2InnerBaseD_bounds hε0 hε1 s).1
  have h2 := mul_nonneg hc (close2InnerBump_nonneg t₁ t₂ s)
  linarith

lemma contDiff_close2InnerDensity (t₁ t₂ ε_in : ℝ) :
    ContDiff ℝ ∞ (close2InnerDensity t₁ t₂ ε_in) :=
  (contDiff_close2InnerBaseD ε_in).add (contDiff_const.mul (contDiff_close2InnerBump t₁ t₂))

/-- Inner push profile `h(t) = ∫ s in 0..t, close2InnerDensity t₁ t₂ ε_in s`. -/
def close2InnerH (t₁ t₂ ε_in t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, close2InnerDensity t₁ t₂ ε_in s

lemma hasDerivAt_close2InnerH (t₁ t₂ ε_in t : ℝ) :
    HasDerivAt (close2InnerH t₁ t₂ ε_in) (close2InnerDensity t₁ t₂ ε_in t) t := by
  have hcont := (contDiff_close2InnerDensity t₁ t₂ ε_in).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

lemma contDiff_close2InnerH (t₁ t₂ ε_in : ℝ) : ContDiff ℝ ∞ (close2InnerH t₁ t₂ ε_in) := by
  have hd : ContDiff ℝ ∞ (deriv (close2InnerH t₁ t₂ ε_in)) := by
    have hEq : deriv (close2InnerH t₁ t₂ ε_in) = close2InnerDensity t₁ t₂ ε_in :=
      funext fun t => (hasDerivAt_close2InnerH t₁ t₂ ε_in t).deriv
    rw [hEq]; exact contDiff_close2InnerDensity t₁ t₂ ε_in
  exact contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hasDerivAt_close2InnerH t₁ t₂ ε_in t).differentiableAt, hd⟩

lemma strictMono_close2InnerH {t₁ t₂ ε_in : ℝ} (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) : StrictMono (close2InnerH t₁ t₂ ε_in) :=
  strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_close2InnerH t₁ t₂ ε_in t).deriv]
    linarith [close2InnerDensity_ge ht0 ht12 ht2 hε0 hε1 t]

lemma close2InnerH_eq_linear {t₁ t₂ ε_in t : ℝ} (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) (ht : t ≤ t₁) :
    close2InnerH t₁ t₂ ε_in t = (ε_in / 2) * t := by
  unfold close2InnerH
  have hEq : Set.EqOn (close2InnerDensity t₁ t₂ ε_in) (fun _ => ε_in / 2) (Set.uIcc 0 t) := by
    intro s hs
    have hs_le : s ≤ t₁ := by
      rcases le_or_gt 0 t with h0t | h0t
      · rw [Set.uIcc_of_le h0t] at hs; linarith [hs.2]
      · rw [Set.uIcc_of_ge h0t.le] at hs; linarith [hs.2]
    unfold close2InnerDensity
    rw [close2InnerBump_zero_of_le ht12 hs_le, mul_zero, add_zero,
      close2InnerBaseD_eq_lo hε0 (by linarith)]
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul]; ring

lemma close2InnerH_one {t₁ t₂ ε_in : ℝ} (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) :
    close2InnerH t₁ t₂ ε_in 1 = 1 := by
  unfold close2InnerH close2InnerDensity
  have h1 : IntervalIntegrable (close2InnerBaseD ε_in) volume 0 1 :=
    (contDiff_close2InnerBaseD ε_in).continuous.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun s =>
      ((1 - ∫ u in (0 : ℝ)..1, close2InnerBaseD ε_in u) / (∫ u in t₁..t₂, close2InnerBump t₁ t₂ u)) *
        close2InnerBump t₁ t₂ s) volume 0 1 :=
    ((contDiff_close2InnerBump t₁ t₂).continuous.const_mul _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
  -- Split `∫₀¹ bump = ∫₀^{t₁} + ∫_{t₁}^{t₂} + ∫_{t₂}^1 = 0 + ∫_{t₁}^{t₂} + 0`:
  have hb := (contDiff_close2InnerBump t₁ t₂).continuous
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hb.intervalIntegrable (μ := volume) 0 t₁) (hb.intervalIntegrable (μ := volume) t₁ 1)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hb.intervalIntegrable (μ := volume) t₁ t₂) (hb.intervalIntegrable (μ := volume) t₂ 1)).symm
  have hz1 : ∫ u in (0 : ℝ)..t₁, close2InnerBump t₁ t₂ u = 0 := by
    have hEq1 : Set.EqOn (close2InnerBump t₁ t₂) (fun _ => 0) (Set.uIcc 0 t₁) := fun u hu => by
      rw [Set.uIcc_of_le ht0.le] at hu; exact close2InnerBump_zero_of_le ht12 hu.2
    rw [intervalIntegral.integral_congr hEq1, intervalIntegral.integral_zero]
  have hz2 : ∫ u in t₂..1, close2InnerBump t₁ t₂ u = 0 := by
    have hEq2 : Set.EqOn (close2InnerBump t₁ t₂) (fun _ => 0) (Set.uIcc t₂ 1) := fun u hu => by
      rw [Set.uIcc_of_le (by linarith : t₂ ≤ 1)] at hu; exact close2InnerBump_zero_of_ge ht12 hu.1
    rw [intervalIntegral.integral_congr hEq2, intervalIntegral.integral_zero]
  have hbeq : ∫ u in (0 : ℝ)..1, close2InnerBump t₁ t₂ u = ∫ u in t₁..t₂, close2InnerBump t₁ t₂ u := by
    rw [hsplit1, hsplit2, hz1, hz2, zero_add, add_zero]
  rw [hbeq, div_mul_cancel₀ _ (close2InnerBump_integral_pos ht12).ne']
  ring

lemma close2InnerH_eq_self_of_one_le {t₁ t₂ ε_in t : ℝ} (ht0 : 0 < t₁) (ht12 : t₁ < t₂)
    (ht2 : t₂ < 1 / 2) (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) (ht : 1 ≤ t) :
    close2InnerH t₁ t₂ ε_in t = t := by
  have hcont := (contDiff_close2InnerDensity t₁ t₂ ε_in).continuous
  unfold close2InnerH
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 t),
    show ∫ s in (0 : ℝ)..1, close2InnerDensity t₁ t₂ ε_in s = 1 from
      close2InnerH_one ht0 ht12 ht2 hε0 hε1]
  have hEq : Set.EqOn (close2InnerDensity t₁ t₂ ε_in) (fun _ => 1) (Set.uIcc 1 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    unfold close2InnerDensity
    rw [close2InnerBump_zero_of_ge ht12 (by linarith [hs.1]), mul_zero, add_zero,
      close2InnerBaseD_eq_one hε0 hs.1]
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

lemma close2InnerH_ge_at_t2 {t₁ t₂ ε_in : ℝ} (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) :
    1 - ε_in ≤ close2InnerH t₁ t₂ ε_in t₂ := by
  have hcont := (contDiff_close2InnerDensity t₁ t₂ ε_in).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 t₂) (hcont.intervalIntegrable (μ := volume) t₂ 1)
  have h1 : close2InnerH t₁ t₂ ε_in t₂ + ∫ s in t₂..1, close2InnerDensity t₁ t₂ ε_in s = 1 := by
    unfold close2InnerH; rw [hsplit]; exact close2InnerH_one ht0 ht12 ht2 hε0 hε1
  have htail : ∫ s in t₂..1, close2InnerDensity t₁ t₂ ε_in s ≤ ε_in := by
    have hEq : Set.EqOn (close2InnerDensity t₁ t₂ ε_in) (close2InnerBaseD ε_in) (Set.uIcc t₂ 1) := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith : t₂ ≤ 1)] at hs
      unfold close2InnerDensity
      rw [close2InnerBump_zero_of_ge ht12 hs.1, mul_zero, add_zero]
    rw [intervalIntegral.integral_congr hEq]
    have hbase_nn : ∀ s ∈ Set.Icc (0 : ℝ) t₂, 0 ≤ close2InnerBaseD ε_in s := fun s _ => by
      linarith [(close2InnerBaseD_bounds hε0 hε1 s).1]
    have hI0 : 0 ≤ ∫ s in (0 : ℝ)..t₂, close2InnerBaseD ε_in s :=
      intervalIntegral.integral_nonneg (by linarith) hbase_nn
    have htot := close2InnerBaseD_integral_lt_one hε0 hε1
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((contDiff_close2InnerBaseD ε_in).continuous.intervalIntegrable (μ := volume) 0 t₂)
      ((contDiff_close2InnerBaseD ε_in).continuous.intervalIntegrable (μ := volume) t₂ 1)
    linarith
  linarith

/-- Smooth scaling factor `μ(t) = h(t) / t`, equal to `ε_in / 2` on `t ≤ t₁` and `1` on `t ≥ 1`. -/
def close2InnerMu (t₁ t₂ ε_in t : ℝ) : ℝ :=
  if t ≤ t₁ / 2 then ε_in / 2 else close2InnerH t₁ t₂ ε_in t / t

lemma close2InnerMu_eq_lo {t₁ t₂ ε_in t : ℝ} (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) (ht : t ≤ t₁) :
    close2InnerMu t₁ t₂ ε_in t = ε_in / 2 := by
  unfold close2InnerMu
  split_ifs with hle
  · rfl
  · push Not at hle
    rw [close2InnerH_eq_linear ht0 ht12 ht2 hε0 hε1 ht]
    field_simp [(by linarith : t ≠ 0)]

lemma close2InnerMu_eq_div {t₁ t₂ ε_in t : ℝ} (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) (ht : 0 < t) :
    close2InnerMu t₁ t₂ ε_in t = close2InnerH t₁ t₂ ε_in t / t := by
  unfold close2InnerMu
  split_ifs with hle
  · rw [close2InnerH_eq_linear ht0 ht12 ht2 hε0 hε1 (by linarith)]
    field_simp [ht.ne']
  · rfl

lemma close2InnerMu_pos {t₁ t₂ ε_in t : ℝ} (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) : 0 < close2InnerMu t₁ t₂ ε_in t := by
  rcases le_or_gt t (t₁ / 2) with hle | hgt
  · rw [close2InnerMu_eq_lo ht0 ht12 ht2 hε0 hε1 (by linarith)]; linarith
  · rw [close2InnerMu_eq_div ht0 ht12 ht2 hε0 hε1 (by linarith)]
    have hh_pos : 0 < close2InnerH t₁ t₂ ε_in t := by
      have h0 : close2InnerH t₁ t₂ ε_in 0 = 0 := by
        rw [close2InnerH_eq_linear ht0 ht12 ht2 hε0 hε1 (by linarith)]; ring
      rw [← h0]; exact strictMono_close2InnerH ht0 ht12 ht2 hε0 hε1 (by linarith)
    exact div_pos hh_pos (by linarith)

lemma contDiff_close2InnerMu {t₁ t₂ ε_in : ℝ} (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) : ContDiff ℝ ∞ (close2InnerMu t₁ t₂ ε_in) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t t₁ with hlt | hge
  · refine (contDiffAt_const (c := ε_in / 2)).congr_of_eventuallyEq ?_
    exact Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs =>
      close2InnerMu_eq_lo ht0 ht12 ht2 hε0 hε1 (le_of_lt hs)
  · refine ((contDiff_close2InnerH t₁ t₂ ε_in).contDiffAt.div contDiffAt_id
        (show id t ≠ 0 by simp only [id]; linarith)).congr_of_eventuallyEq ?_
    exact Filter.mem_of_superset (Ioi_mem_nhds (by linarith : (0 : ℝ) < t)) fun s hs =>
      close2InnerMu_eq_div ht0 ht12 ht2 hε0 hε1 hs

/-- Inner parabolic push `close2InnerPush`: global `C^∞` diffeomorphism of `Euc 2` fixing `{t* ≥ 1}`
pointwise, linear near `(0, 0)`, and pushing `{t* ≥ t₂}` into `{t* ≥ 1 - ε_in}`! -/
def close2InnerPush (δ₀ t₁ t₂ ε_in : ℝ) (z : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![Real.sqrt (close2InnerMu t₁ t₂ ε_in (close2TStar δ₀ z)) * z 0,
    close2InnerMu t₁ t₂ ε_in (close2TStar δ₀ z) * z 1]

lemma close2TStar_close2InnerPush {δ₀ t₁ t₂ ε_in : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 4)
    (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) (z : Euc 2) :
    close2TStar δ₀ (close2InnerPush δ₀ t₁ t₂ ε_in z) =
      close2InnerH t₁ t₂ ε_in (close2TStar δ₀ z) := by
  unfold close2InnerPush
  rw [close2TStar_parab_homog (close2InnerMu_pos ht0 ht12 ht2 hε0 hε1)]
  by_cases hz : z = 0
  · subst hz; rw [close2TStar_zero, mul_zero, close2InnerH_eq_linear ht0 ht12 ht2 hε0 hε1 (by linarith), mul_zero]
  · have ht_pos := close2TStar_pos_of_ne_zero hδ0 hδ1 hz
    rw [close2InnerMu_eq_div ht0 ht12 ht2 hε0 hε1 ht_pos, div_mul_cancel₀ _ ht_pos.ne']

lemma contDiff_close2InnerPush {δ₀ t₁ t₂ ε_in : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 4)
    (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) :
    ContDiff ℝ ∞ (close2InnerPush δ₀ t₁ t₂ ε_in) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ (fun u : Euc 2 => u i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  by_cases hz : z = 0
  · subst hz
    have hopen : IsOpen {u : Euc 2 | close2TStar δ₀ u < t₁} :=
      isOpen_lt (continuous_close2TStar δ₀) continuous_const
    have hmem : (0 : Euc 2) ∈ {u : Euc 2 | close2TStar δ₀ u < t₁} := by
      show close2TStar δ₀ 0 < t₁; rw [close2TStar_zero]; exact ht0
    have hlin : ContDiff ℝ ∞ (fun u : Euc 2 =>
        (WithLp.toLp 2 ![Real.sqrt (ε_in / 2) * u 0, (ε_in / 2) * u 1] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const.mul (hp 0)
        · exact contDiff_const.mul (hp 1))
    refine hlin.contDiffAt.congr_of_eventuallyEq ?_
    exact Filter.mem_of_superset (hopen.mem_nhds hmem) fun u hu => by
      change close2InnerPush δ₀ t₁ t₂ ε_in u = _
      unfold close2InnerPush
      rw [close2InnerMu_eq_lo ht0 ht12 ht2 hε0 hε1 (le_of_lt hu)]
  · have hμ_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => close2InnerMu t₁ t₂ ε_in (close2TStar δ₀ u)) z :=
      (contDiff_close2InnerMu ht0 ht12 ht2 hε0 hε1).contDiffAt.comp z (contDiffAt_close2TStar hδ0 hδ1 hz)
    have hsqrt_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => Real.sqrt (close2InnerMu t₁ t₂ ε_in (close2TStar δ₀ u))) z :=
      hμ_cd.sqrt (close2InnerMu_pos ht0 ht12 ht2 hε0 hε1).ne'
    have hpi : ContDiffAt ℝ ∞ (fun u : Euc 2 => fun i : Fin 2 => close2InnerPush δ₀ t₁ t₂ ε_in u i) z := by
      rw [contDiffAt_pi]; intro i; fin_cases i
      · exact hsqrt_cd.mul (hp 0).contDiffAt
      · exact hμ_cd.mul (hp 1).contDiffAt
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp z hpi

lemma injective_close2InnerPush {δ₀ t₁ t₂ ε_in : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 4)
    (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) :
    Function.Injective (close2InnerPush δ₀ t₁ t₂ ε_in) := by
  intro u v hEq
  have ht_eq : close2TStar δ₀ u = close2TStar δ₀ v := by
    have h := congrArg (close2TStar δ₀) hEq
    rw [close2TStar_close2InnerPush hδ0 hδ1 ht0 ht12 ht2 hε0 hε1,
      close2TStar_close2InnerPush hδ0 hδ1 ht0 ht12 ht2 hε0 hε1] at h
    exact (strictMono_close2InnerH ht0 ht12 ht2 hε0 hε1).injective h
  have hμ_pos := close2InnerMu_pos ht0 ht12 ht2 hε0 hε1 (t := close2TStar δ₀ v)
  have h0 := congrArg (fun p : Euc 2 => p 0) hEq
  have h1 := congrArg (fun p : Euc 2 => p 1) hEq
  simp only [close2InnerPush, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, ht_eq] at h0 h1
  ext i; fin_cases i
  · exact mul_left_cancel₀ (Real.sqrt_pos.mpr hμ_pos).ne' h0
  · exact mul_left_cancel₀ hμ_pos.ne' h1

lemma bijective_fderiv_close2InnerPush {δ₀ t₁ t₂ ε_in : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 4)
    (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) (z : Euc 2) :
    Function.Bijective (fderiv ℝ (close2InnerPush δ₀ t₁ t₂ ε_in) z) := by
  -- Use `close2TStar (P z) = h (close2TStar z)`: if `dP_z(v) = 0`, then `h'(t*(z)) * dt*_z(v) = 0`,
  -- so `dt*_z(v) = 0`, so `d(μ ∘ t*)_z(v) = 0`, so `0 = dP_z(v) = (√μ v₀, μ v₁)` ⇒ `v = 0`!
  have hdiff := (contDiff_close2InnerPush hδ0 hδ1 ht0 ht12 ht2 hε0 hε1).differentiable (by simp) z
  have hker : ∀ v : Euc 2, fderiv ℝ (close2InnerPush δ₀ t₁ t₂ ε_in) z v = 0 → v = 0 := by
    intro v hv
    by_cases hz : z = 0
    · subst hz
      have hopen : IsOpen {u : Euc 2 | close2TStar δ₀ u < t₁} :=
        isOpen_lt (continuous_close2TStar δ₀) continuous_const
      have hmem : (0 : Euc 2) ∈ {u : Euc 2 | close2TStar δ₀ u < t₁} := by
        show close2TStar δ₀ 0 < t₁; rw [close2TStar_zero]; exact ht0
      let L : Euc 2 →L[ℝ] Euc 2 :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi (Fin.cases
            (Real.sqrt (ε_in / 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
            (fun _ => (ε_in / 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))))
      have hev : close2InnerPush δ₀ t₁ t₂ ε_in =ᶠ[𝓝 0] L :=
        Filter.mem_of_superset (hopen.mem_nhds hmem) fun u hu => by
          change close2InnerPush δ₀ t₁ t₂ ε_in u = L u
          ext i; fin_cases i
          · change Real.sqrt (close2InnerMu t₁ t₂ ε_in (close2TStar δ₀ u)) * u 0 = Real.sqrt (ε_in / 2) * u 0
            rw [close2InnerMu_eq_lo ht0 ht12 ht2 hε0 hε1 (le_of_lt hu)]
          · change close2InnerMu t₁ t₂ ε_in (close2TStar δ₀ u) * u 1 = (ε_in / 2) * u 1
            rw [close2InnerMu_eq_lo ht0 ht12 ht2 hε0 hε1 (le_of_lt hu)]
      rw [hev.fderiv_eq, L.fderiv] at hv
      have h0 : Real.sqrt (ε_in / 2) * v 0 = 0 := by
        have h := congrArg (fun p : Euc 2 => p 0) hv
        exact h
      have h1 : (ε_in / 2) * v 1 = 0 := by
        have h := congrArg (fun p : Euc 2 => p 1) hv
        exact h
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left (Real.sqrt_pos.mpr (by linarith)).ne'
      · exact (mul_eq_zero.mp h1).resolve_left (by linarith)
    · have hPz_ne : close2InnerPush δ₀ t₁ t₂ ε_in z ≠ 0 := fun h0 => by
        have ht := close2TStar_close2InnerPush hδ0 hδ1 ht0 ht12 ht2 hε0 hε1 z
        rw [h0, close2TStar_zero] at ht
        have hpos : 0 < close2InnerH t₁ t₂ ε_in (close2TStar δ₀ z) := by
          have h0' : close2InnerH t₁ t₂ ε_in 0 = 0 := by
            rw [close2InnerH_eq_linear ht0 ht12 ht2 hε0 hε1 (by linarith)]; ring
          rw [← h0']
          exact strictMono_close2InnerH ht0 ht12 ht2 hε0 hε1 (close2TStar_pos_of_ne_zero hδ0 hδ1 hz)
        linarith
      have hdt_z := (contDiffAt_close2TStar hδ0 hδ1 hz).differentiableAt (by simp)
      have hdt_Pz := (contDiffAt_close2TStar hδ0 hδ1 hPz_ne).differentiableAt (by simp)
      have hdh := hasDerivAt_close2InnerH t₁ t₂ ε_in (close2TStar δ₀ z)
      have hcomp1 := hdt_Pz.hasFDerivAt.comp z hdiff.hasFDerivAt
      have hcomp2 := hdh.comp_hasFDerivAt z hdt_z.hasFDerivAt
      have hEq_fun : close2TStar δ₀ ∘ close2InnerPush δ₀ t₁ t₂ ε_in =
          close2InnerH t₁ t₂ ε_in ∘ close2TStar δ₀ :=
        funext (close2TStar_close2InnerPush hδ0 hδ1 ht0 ht12 ht2 hε0 hε1)
      rw [hEq_fun] at hcomp1
      have hfd_eq := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) (hcomp1.unique hcomp2)
      have hdt_v_mul : close2InnerDensity t₁ t₂ ε_in (close2TStar δ₀ z) *
          fderiv ℝ (close2TStar δ₀) z v = 0 := by
        simpa [hv] using hfd_eq.symm
      have hd_pos : 0 < close2InnerDensity t₁ t₂ ε_in (close2TStar δ₀ z) := by
        linarith [close2InnerDensity_ge ht0 ht12 ht2 hε0 hε1 (close2TStar δ₀ z)]
      have hdt_v : fderiv ℝ (close2TStar δ₀) z v = 0 :=
        (mul_eq_zero.mp hdt_v_mul).resolve_left hd_pos.ne'
      -- Now differentiate `u ↦ (√μ(t* u) * u 0, μ(t* u) * u 1)` at `z`:
      have hμ_diff := ((contDiff_close2InnerMu ht0 ht12 ht2 hε0 hε1).differentiable (by simp)
        (close2TStar δ₀ z)).hasDerivAt
      have hμ_pos := close2InnerMu_pos ht0 ht12 ht2 hε0 hε1 (t := close2TStar δ₀ z)
      have hμ_comp := hμ_diff.comp_hasFDerivAt z hdt_z.hasFDerivAt
      have hsqrt_comp := hμ_comp.sqrt hμ_pos.ne'
      have hfd0 := hsqrt_comp.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have hfd1 := hμ_comp.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have h0_eq := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v)
        ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp z hdiff.hasFDerivAt).unique hfd0)
      have h1_eq := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v)
        ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).comp z hdiff.hasFDerivAt).unique hfd1)
      have hv0_mul : Real.sqrt (close2InnerMu t₁ t₂ ε_in (close2TStar δ₀ z)) * v 0 = 0 := by
        simpa [hv, hdt_v] using h0_eq.symm
      have hv1_mul : close2InnerMu t₁ t₂ ε_in (close2TStar δ₀ z) * v 1 = 0 := by
        simpa [hv, hdt_v] using h1_eq.symm
      ext i; fin_cases i
      · exact (mul_eq_zero.mp hv0_mul).resolve_left (Real.sqrt_pos.mpr hμ_pos).ne'
      · exact (mul_eq_zero.mp hv1_mul).resolve_left hμ_pos.ne'
  have hinj : Function.Injective (fderiv ℝ (close2InnerPush δ₀ t₁ t₂ ε_in) z) := fun v₁ v₂ hEq =>
    sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, hEq, sub_self]))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma close2InnerPush_eq_self_of_ge_one {δ₀ t₁ t₂ ε_in : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 4)
    (ht0 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1 / 2)
    (hε0 : 0 < ε_in) (hε1 : ε_in ≤ 1 / 4) {z : Euc 2} (hz : 1 ≤ close2TStar δ₀ z) :
    close2InnerPush δ₀ t₁ t₂ ε_in z = z := by
  have hμ1 : close2InnerMu t₁ t₂ ε_in (close2TStar δ₀ z) = 1 := by
    rw [close2InnerMu_eq_div ht0 ht12 ht2 hε0 hε1 (by linarith),
      close2InnerH_eq_self_of_one_le ht0 ht12 ht2 hε0 hε1 hz, div_self (by linarith)]
  ext i; fin_cases i <;> simp [close2InnerPush, hμ1]

end OuterAndInnerCompression

/-! ## Section 3: Composite 2D Map `close2Psi2` & Full 4D Collar Embedding `close2CollarEmbed` -/

section CompositeCollarEmbed

/-- Concrete numeric parameters derived from collar thickening radius `r_e ∈ (0, 1/4]`. -/
def close2Alpha (r_e : ℝ) : ℝ := r_e / 100
def close2Alpha2 (r_e : ℝ) : ℝ := (r_e / 100) ^ 2
def close2Delta0 (r_e : ℝ) : ℝ := r_e / 100
def close2EpsIn (r_e : ℝ) : ℝ := r_e / 100
def close2SigmaV (r_e : ℝ) : ℝ := r_e / 100

lemma close2Params_pos {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    0 < close2Alpha r_e ∧ close2Alpha r_e ≤ 1 / 400 ∧
    0 < close2Alpha2 r_e ∧ close2Alpha2 r_e ≤ 1 / 160000 ∧
    0 < close2Delta0 r_e ∧ close2Delta0 r_e < 1 / 4 ∧
    0 < close2EpsIn r_e ∧ close2EpsIn r_e ≤ 1 / 4 ∧
    0 < close2SigmaV r_e := by
  unfold close2Alpha close2Alpha2 close2Delta0 close2EpsIn close2SigmaV
  refine ⟨by linarith, by linarith, by positivity, by nlinarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

/-- Uniform lower bound `t₂ = 1 / 20000` on `close2TStar` over `{‖w‖ ≥ 3/128}` under `close2OuterCompress ∘ close2Psi2Pre`. -/
def close2T1 : ℝ := 1 / 100000
def close2T2 : ℝ := 1 / 20000

/-- Composite 2D `C^∞` diffeomorphism `close2Psi2 r_e : Euc 2 → Euc 2`. -/
def close2Psi2 (r_e : ℝ) (w : Euc 2) : Euc 2 :=
  close2InnerPush (close2Delta0 r_e) close2T1 close2T2 (close2EpsIn r_e)
    (close2OuterCompress (close2Alpha2 r_e) (close2Psi2Pre (close2Alpha r_e) w))

lemma contDiff_close2Psi2 {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    ContDiff ℝ ∞ (close2Psi2 r_e) := by
  obtain ⟨hα, _, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  exact (contDiff_close2InnerPush hδ0 hδ1 (by unfold close2T1; norm_num)
    (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1).comp
    ((contDiff_close2OuterCompress hα₂).comp (contDiff_close2Psi2Pre hα))

lemma injective_close2Psi2 {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    Function.Injective (close2Psi2 r_e) := by
  obtain ⟨hα, _, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  exact (injective_close2InnerPush hδ0 hδ1 (by unfold close2T1; norm_num)
    (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1).comp
    ((injective_close2OuterCompress hα₂).comp (injective_close2Psi2Pre hα))

lemma bijective_fderiv_close2Psi2 {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) (w : Euc 2) :
    Function.Bijective (fderiv ℝ (close2Psi2 r_e) w) := by
  obtain ⟨hα, _, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  have h1 := ((contDiff_close2Psi2Pre hα).differentiable (by simp) w).hasFDerivAt
  have h2 := ((contDiff_close2OuterCompress hα₂).differentiable (by simp)
    (close2Psi2Pre (close2Alpha r_e) w)).hasFDerivAt
  have h3 := ((contDiff_close2InnerPush (t₁ := close2T1) (t₂ := close2T2) hδ0 hδ1
    (by unfold close2T1; norm_num) (by unfold close2T1 close2T2; norm_num)
    (by unfold close2T2; norm_num) hε0 hε1).differentiable
    (by simp) (close2OuterCompress (close2Alpha2 r_e) (close2Psi2Pre (close2Alpha r_e) w))).hasFDerivAt
  have hcomp := h3.comp w (h2.comp w h1)
  rw [show close2Psi2 r_e = close2InnerPush (close2Delta0 r_e) close2T1 close2T2 (close2EpsIn r_e) ∘
      (close2OuterCompress (close2Alpha2 r_e) ∘ close2Psi2Pre (close2Alpha r_e)) from rfl, hcomp.fderiv]
  exact (bijective_fderiv_close2InnerPush (t₁ := close2T1) (t₂ := close2T2) hδ0 hδ1
    (by unfold close2T1; norm_num) (by unfold close2T1 close2T2; norm_num)
    (by unfold close2T2; norm_num) hε0 hε1 _).comp
    ((bijective_fderiv_close2OuterCompress hα₂ _).comp (bijective_fderiv_close2Psi2Pre hα w))

/-- Exact sheet characterization for `close2Psi2`! -/
lemma close2Psi2_mem_sheetG_iff {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) (w : Euc 2) :
    close2Psi2 r_e w 1 = 1 - close2Psi2 r_e w 0 ^ 2 ↔ w 1 = close2G0 (w 0) := by
  obtain ⟨hα, _, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  have hparab_fixed : ∀ z : Euc 2, z 1 = 1 - z 0 ^ 2 →
      close2InnerPush (close2Delta0 r_e) close2T1 close2T2 (close2EpsIn r_e)
        (close2OuterCompress (close2Alpha2 r_e) z) = z := fun z hz => by
    have h1 : close2OuterCompress (close2Alpha2 r_e) z = z :=
      close2OuterCompress_eq_self_of_le (by rw [hz]; linarith)
    rw [h1]
    refine close2InnerPush_eq_self_of_ge_one hδ0 hδ1 (by unfold close2T1; norm_num)
      (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1 ?_
    exact (close2TStar_gt_one_of_parabRadius_ge_one hδ0 hδ1 (by
      rw [hz]; rcases le_or_gt 0 (1 - z 0 ^ 2) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith)).le
  constructor
  · intro hG
    let z_target : Euc 2 := WithLp.toLp 2 ![close2Psi2 r_e w 0, close2Psi2 r_e w 1]
    have hz_eq : z_target = close2Psi2 r_e w := by ext i; fin_cases i <;> rfl
    have hfix := hparab_fixed z_target hG
    have hinj := (injective_close2InnerPush (t₁ := close2T1) (t₂ := close2T2) hδ0 hδ1
      (by unfold close2T1; norm_num) (by unfold close2T1 close2T2; norm_num)
      (by unfold close2T2; norm_num) hε0 hε1).comp
      (injective_close2OuterCompress hα₂)
    have hpre_eq : close2Psi2Pre (close2Alpha r_e) w = z_target :=
      hinj (by simpa [close2Psi2, hz_eq] using hfix.symm)
    rw [← close2Psi2Pre_mem_sheetG_iff hα, hpre_eq]; exact hG
  · intro hw
    have hpre := (close2Psi2Pre_mem_sheetG_iff hα w).mpr hw
    have hfix := hparab_fixed (close2Psi2Pre (close2Alpha r_e) w) hpre
    unfold close2Psi2
    rw [hfix]; exact hpre

lemma close2Psi2_mem_sheetF_iff {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) (w : Euc 2) :
    close2Psi2 r_e w 1 = close2Psi2 r_e w 0 ^ 2 - 1 ↔ w 1 = -1 / 2 := by
  obtain ⟨hα, _, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  have hparab_fixed : ∀ z : Euc 2, z 1 = z 0 ^ 2 - 1 →
      close2InnerPush (close2Delta0 r_e) close2T1 close2T2 (close2EpsIn r_e)
        (close2OuterCompress (close2Alpha2 r_e) z) = z := fun z hz => by
    have h1 : close2OuterCompress (close2Alpha2 r_e) z = z :=
      close2OuterCompress_eq_self_of_le (by rw [hz]; linarith [show (z 0 ^ 2 - 1) ^ 2 = (1 - z 0 ^ 2) ^ 2 by ring])
    rw [h1]
    refine close2InnerPush_eq_self_of_ge_one hδ0 hδ1 (by unfold close2T1; norm_num)
      (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1 ?_
    exact (close2TStar_gt_one_of_parabRadius_ge_one hδ0 hδ1 (by
      rw [hz]; rcases le_or_gt 0 (z 0 ^ 2 - 1) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith)).le
  constructor
  · intro hF
    let z_target : Euc 2 := WithLp.toLp 2 ![close2Psi2 r_e w 0, close2Psi2 r_e w 1]
    have hz_eq : z_target = close2Psi2 r_e w := by ext i; fin_cases i <;> rfl
    have hfix := hparab_fixed z_target hF
    have hinj := (injective_close2InnerPush (t₁ := close2T1) (t₂ := close2T2) hδ0 hδ1
      (by unfold close2T1; norm_num) (by unfold close2T1 close2T2; norm_num)
      (by unfold close2T2; norm_num) hε0 hε1).comp
      (injective_close2OuterCompress hα₂)
    have hpre_eq : close2Psi2Pre (close2Alpha r_e) w = z_target :=
      hinj (by simpa [close2Psi2, hz_eq] using hfix.symm)
    rw [← close2Psi2Pre_mem_sheetF_iff hα, hpre_eq]; exact hF
  · intro hw
    have hpre := (close2Psi2Pre_mem_sheetF_iff hα w).mpr hw
    have hfix := hparab_fixed (close2Psi2Pre (close2Alpha r_e) w) hpre
    unfold close2Psi2
    rw [hfix]; exact hpre

lemma close2Psi2_dp {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) (s : Bool) :
    close2Psi2 r_e (WithLp.toLp 2 ![if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2), -1 / 2]) =
      WithLp.toLp 2 ![if s then (1 : ℝ) else -1, 0] := by
  obtain ⟨hα, _, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  unfold close2Psi2
  rw [close2Psi2Pre_dp hα s]
  set p : Euc 2 := WithLp.toLp 2 ![if s then (1 : ℝ) else -1, 0]
  have hp0sq : p 0 ^ 2 = 1 := by cases s <;> simp [p]
  have h1 : close2OuterCompress (close2Alpha2 r_e) p = p :=
    close2OuterCompress_eq_self_of_le (by simp [p, hp0sq]; linarith)
  rw [h1]
  refine close2InnerPush_eq_self_of_ge_one hδ0 hδ1 (by unfold close2T1; norm_num)
    (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1 ?_
  exact (close2TStar_gt_one_of_parabRadius_ge_one hδ0 hδ1 (by simp [p, hp0sq])).le

/-- For `‖w‖ ≤ 1/8`, `close2Psi2 r_e w` stays strictly inside `parabLensInt2D`. -/
lemma close2Psi2_inner_mem_intLens {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {w : Euc 2} (hw : ‖w‖ ≤ 1 / 8) :
    |close2Psi2 r_e w 0| < 1 ∧
      close2Psi2 r_e w 0 ^ 2 - 1 < close2Psi2 r_e w 1 ∧
      close2Psi2 r_e w 1 < 1 - close2Psi2 r_e w 0 ^ 2 := by
  obtain ⟨hα, _, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  obtain ⟨hz0, hlo, hhi⟩ := close2Psi2Pre_inner_mem_intLens hα hw
  set z := close2Psi2Pre (close2Alpha r_e) w
  have hz_abs : |z 1| < 1 - z 0 ^ 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h1 : close2OuterCompress (close2Alpha2 r_e) z = z :=
    close2OuterCompress_eq_self_of_le (by
      have hsq : z 1 ^ 2 ≤ (1 - z 0 ^ 2) ^ 2 := by rw [← sq_abs (z 1)]; nlinarith [abs_nonneg (z 1)]
      linarith)
  unfold close2Psi2; rw [h1]
  -- If `t*(z) < 1`, then `t*(P(z)) = h(t*(z)) < h(1) = 1` → inside `parabLensInt2D`!
  -- Wait: what if `t*(z) ≥ 1` while `z` is in `parabLensInt2D`? Then `P(z) = z` (FIXED!) → STILL inside `parabLensInt2D`!
  rcases lt_or_ge (close2TStar (close2Delta0 r_e) z) 1 with hlt | hge
  · have hlt' : close2TStar (close2Delta0 r_e)
        (close2InnerPush (close2Delta0 r_e) close2T1 close2T2 (close2EpsIn r_e) z) < 1 := by
      rw [close2TStar_close2InnerPush hδ0 hδ1 (by unfold close2T1; norm_num)
        (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1,
        ← close2InnerH_one (t₁ := close2T1) (t₂ := close2T2) (ε_in := close2EpsIn r_e)
          (by unfold close2T1; norm_num) (by unfold close2T1 close2T2; norm_num)
          (by unfold close2T2; norm_num) hε0 hε1]
      exact strictMono_close2InnerH (by unfold close2T1; norm_num)
        (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1 hlt
    exact close2TStar_lt_one_imp_intLens hδ0 hδ1 hlt'
  · rw [close2InnerPush_eq_self_of_ge_one hδ0 hδ1 (by unfold close2T1; norm_num)
      (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1 hge]
    exact ⟨hz0, hlo, hhi⟩

/-- Helper 1 for `close2Psi2_mem_thickening`: `t*(zout) ≥ close2T2` on `‖w‖ ≥ 3 / 128`. -/
private lemma close2Psi2_tStar_zout_ge {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {w : Euc 2} (hw : 3 / 128 ≤ ‖w‖) :
    close2T2 ≤ close2TStar (close2Delta0 r_e)
      (close2OuterCompress (close2Alpha2 r_e) (close2Psi2Pre (close2Alpha r_e) w)) := by
  obtain ⟨hα, hα_le, hα₂, hα₂_le, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  set zpre := close2Psi2Pre (close2Alpha r_e) w
  set zout := close2OuterCompress (close2Alpha2 r_e) zpre
  have hzout0 : zout 0 = close2Phi1 (close2Alpha r_e) (w 0) := rfl
  by_cases hw0_big : 1 / 64 ≤ |w 0|
  · have hsq0 : 1 / 2048 ≤ zout 0 ^ 2 := by
      rw [hzout0]
      by_cases hle : 2 * w 0 ^ 2 ≤ 1 + close2Alpha r_e
      · rw [close2Phi1_eq_linear hle, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← sq_abs (w 0)]
        nlinarith only [hw0_big, abs_nonneg (w 0)]
      · push Not at hle
        have := close2Phi1_sq_gt_one hα (by linarith only [hle, hα] : 1 < 2 * w 0 ^ 2)
        linarith only [this]
    have hts_ge : zout 0 ^ 2 ≤ close2TStar (close2Delta0 r_e) zout := by
      unfold close2TStar
      rw [le_div_iff₀ (by linarith only [hδ1] : 0 < 1 - 2 * close2Delta0 r_e)]
      have hsqrt : close2Delta0 r_e * zout 0 ^ 2 ≤
          Real.sqrt (close2Delta0 r_e ^ 2 * zout 0 ^ 4 + (1 - 2 * close2Delta0 r_e) * zout 1 ^ 2) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ close2Delta0 r_e * zout 0 ^ 2)]
        exact Real.sqrt_le_sqrt (by nlinarith only [hδ1, sq_nonneg (zout 1)])
      nlinarith only [hδ0, hδ1, hsqrt, sq_nonneg (zout 0)]
    unfold close2T2; linarith only [hts_ge, hsq0]
  · push Not at hw0_big
    have hw1_big : 1 / 64 ≤ |w 1| := by
      have hnsq : (3 / 128 : ℝ) ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2 := by
        have : (3 / 128 : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith only [hw]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      have hw0_sq : w 0 ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by rw [← sq_abs (w 0)]; nlinarith only [hw0_big, abs_nonneg (w 0)]
      have : (1 / 64 : ℝ) ^ 2 ≤ w 1 ^ 2 := by nlinarith only [hnsq, hw0_sq]
      rw [← sq_abs (w 1)] at this; nlinarith only [this, abs_nonneg (w 1)]
    have hw0_sq : w 0 ^ 2 < 1 / 4096 := by rw [← sq_abs (w 0)]; nlinarith only [hw0_big, abs_nonneg (w 0)]
    have hst_hi : Real.smoothTransition (1 - w 0 ^ 2) ≤ 1 := Real.smoothTransition.le_one _
    have hst_lo' : 999 / 1000 ≤ Real.smoothTransition (1 - w 0 ^ 2) := by
      rcases le_or_gt 1 (1 - w 0 ^ 2) with h1 | h1
      · rw [Real.smoothTransition.one_of_one_le h1]; norm_num
      · have h0 : 0 < 1 - w 0 ^ 2 := by linarith only [hw0_sq]
        have h1u : 0 < 1 - (1 - w 0 ^ 2) := by linarith only [h1]
        unfold Real.smoothTransition
        simp only [expNegInvGlue, not_le.mpr h0, not_le.mpr h1u, ↓reduceIte]
        have hpos : 0 < Real.exp (-(1 - w 0 ^ 2)⁻¹) + Real.exp (-(1 - (1 - w 0 ^ 2))⁻¹) := by positivity
        rw [le_div_iff₀ hpos]
        have hdiff : (1000 : ℝ) ≤ (1 - (1 - w 0 ^ 2))⁻¹ - (1 - w 0 ^ 2)⁻¹ := by
          have h1' : (4096 : ℝ) ≤ (1 - (1 - w 0 ^ 2))⁻¹ :=
            (le_inv_comm₀ (by norm_num) h1u).mpr (by linarith only [hw0_sq])
          have h2' : (1 - w 0 ^ 2)⁻¹ ≤ 2 := (inv_le_comm₀ h0 (by norm_num)).mpr (by linarith only [hw0_sq])
          linarith only [h1', h2']
        have hexp : (999 : ℝ) ≤ Real.exp ((1 - (1 - w 0 ^ 2))⁻¹ - (1 - w 0 ^ 2)⁻¹) := by
          linarith [Real.add_one_le_exp ((1 - (1 - w 0 ^ 2))⁻¹ - (1 - w 0 ^ 2)⁻¹)]
        have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(1 - (1 - w 0 ^ 2))⁻¹)).le
        rw [← Real.exp_add, show (1 - (1 - w 0 ^ 2))⁻¹ - (1 - w 0 ^ 2)⁻¹ + -(1 - (1 - w 0 ^ 2))⁻¹ =
            -(1 - w 0 ^ 2)⁻¹ by ring] at hmul
        linarith only [hmul]
    have hH_eq : (1 - 2 * w 0 ^ 2) * close2SlopeH (2 * w 0 ^ 2) = 2 * Real.smoothTransition (1 - w 0 ^ 2) - 1 := by
      have h := close2SlopeH_mul_sub (2 * w 0 ^ 2)
      have harg : 1 - 2 * w 0 ^ 2 / 2 = 1 - w 0 ^ 2 := by ring
      rwa [harg] at h
    have hH_pos : 0 < close2SlopeH (2 * w 0 ^ 2) := close2SlopeH_pos _
    have hS_eq : close2SlopeS (close2Alpha r_e) (w 0) = 2 / close2SlopeH (2 * w 0 ^ 2) :=
      close2SlopeS_eq_inner (by linarith only [hw0_sq, hα])
    have hphi_eq : close2Phi1 (close2Alpha r_e) (w 0) = Real.sqrt 2 * w 0 :=
      close2Phi1_eq_linear (by linarith only [hw0_sq, hα])
    have hphi_sq : close2Phi1 (close2Alpha r_e) (w 0) ^ 2 = 2 * w 0 ^ 2 := by
      rw [hphi_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    set Sval := Real.smoothTransition (1 - w 0 ^ 2)
    set Hval := close2SlopeH (2 * w 0 ^ 2)
    have hH_pos' : 0 < Hval := hH_pos
    have hS_lo' : 999 / 1000 ≤ Sval := hst_lo'
    have hS_hi' : Sval ≤ 1 := hst_hi
    have hH_eq' : (1 - 2 * w 0 ^ 2) * Hval = 2 * Sval - 1 := hH_eq
    have hH_lo' : 9 / 10 ≤ Hval := by nlinarith only [hH_eq', hS_lo', hw0_sq, hH_pos']
    have hH_hi' : Hval ≤ 11 / 10 := by nlinarith only [hH_eq', hS_hi', hw0_sq, hH_pos']
    have hzpre1_eq : zpre 1 = (2 / Hval) * w 1 + (1 / Hval - (1 - 2 * w 0 ^ 2)) := by
      change (1 - close2Phi1 (close2Alpha r_e) (w 0) ^ 2) +
          close2SlopeS (close2Alpha r_e) (w 0) * (w 1 - close2G0 (w 0)) = _
      rw [hphi_sq, hS_eq]
      unfold close2G0
      change (1 - 2 * w 0 ^ 2) + (2 / Hval) * (w 1 - (2 * Sval - 3 / 2)) = _
      field_simp [hH_pos'.ne']
      linarith only [hH_eq']
    have herr_small : |1 / Hval - (1 - 2 * w 0 ^ 2)| ≤ 1 / 200 := by
      have hEq : 1 / Hval - (1 - 2 * w 0 ^ 2) =
          (1 - 2 * w 0 ^ 2) * (2 * (1 - Sval)) / (2 * Sval - 1) := by
        have hne1 : 2 * Sval - 1 ≠ 0 := by linarith only [hS_lo']
        field_simp [hH_pos'.ne', hne1]
        linarith only [hH_eq']
      rw [hEq, abs_of_nonneg (div_nonneg (mul_nonneg (by linarith only [hw0_sq]) (by linarith only [hS_hi'])) (by linarith only [hS_lo']))]
      rw [div_le_iff₀ (by linarith only [hS_lo'])]; nlinarith only [hw0_sq, hS_lo', hS_hi']
    have hzpre1_big : 1 / 100 ≤ |zpre 1| := by
      have h1 : 1 / 40 ≤ |(2 / Hval) * w 1| := by
        rw [abs_mul, abs_of_pos (div_pos (by norm_num) hH_pos')]
        have hge : (18 / 11 : ℝ) ≤ 2 / Hval := by
          rw [le_div_iff₀ hH_pos']; linarith only [hH_hi']
        nlinarith only [hge, hw1_big]
      have htri := abs_sub_abs_le_abs_sub ((2 / Hval) * w 1) (-(1 / Hval - (1 - 2 * w 0 ^ 2)))
      rw [sub_neg_eq_add, abs_neg, ← hzpre1_eq] at htri
      linarith only [htri, h1, herr_small]
    have hzout1_big : 1 / 100 ≤ |zout 1| := by
      change 1 / 100 ≤ |close2OuterCompress1 (close2Alpha2 r_e) (zpre 0) (zpre 1)|
      unfold close2OuterCompress1
      split_ifs with hle hge
      · exact hzpre1_big
      · have hB : (1 / 2 : ℝ) ^ 2 ≤ (1 - zpre 0 ^ 2) ^ 2 := by
          change (1 / 2 : ℝ) ^ 2 ≤ (1 - close2Phi1 (close2Alpha r_e) (w 0) ^ 2) ^ 2
          rw [hphi_sq]; nlinarith only [hw0_sq]
        have hf := close2FComp_ge_of_ge hα₂ (by linarith only [hle] : close2Alpha2 r_e ≤ zpre 1 ^ 2 - (1 - zpre 0 ^ 2) ^ 2)
        rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have : (1 / 100 : ℝ) ^ 2 ≤ (1 - zpre 0 ^ 2) ^ 2 + close2FComp (close2Alpha2 r_e) (zpre 1 ^ 2 - (1 - zpre 0 ^ 2) ^ 2) := by
          linarith only [hB, hf, hα₂]
        exact (Real.le_sqrt (by norm_num) (by linarith only [this])).mpr this
      · have hB : (1 / 2 : ℝ) ^ 2 ≤ (1 - zpre 0 ^ 2) ^ 2 := by
          change (1 / 2 : ℝ) ^ 2 ≤ (1 - close2Phi1 (close2Alpha r_e) (w 0) ^ 2) ^ 2
          rw [hphi_sq]; nlinarith only [hw0_sq]
        have hf := close2FComp_ge_of_ge hα₂ (by linarith only [hle] : close2Alpha2 r_e ≤ zpre 1 ^ 2 - (1 - zpre 0 ^ 2) ^ 2)
        rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have : (1 / 100 : ℝ) ^ 2 ≤ (1 - zpre 0 ^ 2) ^ 2 + close2FComp (close2Alpha2 r_e) (zpre 1 ^ 2 - (1 - zpre 0 ^ 2) ^ 2) := by
          linarith only [hB, hf, hα₂]
        exact (Real.le_sqrt (by norm_num) (by linarith only [this])).mpr this
    have hts_ge : |zout 1| ≤ close2TStar (close2Delta0 r_e) zout := by
      unfold close2TStar
      rw [le_div_iff₀ (by linarith only [hδ1] : 0 < 1 - 2 * close2Delta0 r_e)]
      have hsqrt : (1 - 2 * close2Delta0 r_e) * |zout 1| ≤
          Real.sqrt (close2Delta0 r_e ^ 2 * zout 0 ^ 4 + (1 - 2 * close2Delta0 r_e) * zout 1 ^ 2) := by
        refine (Real.le_sqrt (by nlinarith only [hδ1, abs_nonneg (zout 1)])
          (by nlinarith only [hδ1, sq_nonneg (zout 0 ^ 2), sq_nonneg (zout 1)])).mpr ?_
        rw [mul_pow, sq_abs]
        have h1 : (1 - 2 * close2Delta0 r_e) ^ 2 * zout 1 ^ 2 ≤ (1 - 2 * close2Delta0 r_e) * zout 1 ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hδ0, hδ1]) (sq_nonneg (zout 1))
        have h2 : 0 ≤ close2Delta0 r_e ^ 2 * zout 0 ^ 4 := by positivity
        linarith only [h1, h2]
      nlinarith only [hδ1, hsqrt, sq_nonneg (zout 0)]
    unfold close2T2; linarith only [hts_ge, hzout1_big]

/-- Helper 2 for `close2Psi2_mem_thickening`: projection of any point near `parabLensBdry2D`. -/
private lemma close2Psi2_dist_of_bounds {r_e : ℝ} (hr : 0 < r_e) {z : Euc 2}
    (hz0_hi : z 0 ^ 2 < 1 + 3 * close2Alpha r_e)
    (hz1_hi : |z 1| < |1 - z 0 ^ 2| + 2 * close2Alpha r_e)
    (hlow : 1 - 4 * close2Alpha r_e ≤ z 0 ^ 2 + |z 1|) :
    ∃ q ∈ parabLensBdry2D, dist z q < r_e / 2 := by
  set a := close2Alpha r_e
  have ha_eq : a = r_e / 100 := rfl
  have hα : 0 < a := by unfold a close2Alpha; linarith only [hr]
  rcases le_or_gt (|z 0|) 1 with hle1 | hgt1
  · let sgn : ℝ := if 0 ≤ z 1 then 1 else -1
    let q : Euc 2 := WithLp.toLp 2 ![z 0, sgn * (1 - z 0 ^ 2)]
    have hq_mem : q ∈ parabLensBdry2D := by
      refine ⟨hle1, ?_⟩
      dsimp only [q, sgn]; split_ifs
      · right; simp
      · left; simp
    refine ⟨q, hq_mem, ?_⟩
    have hz0_sq : z 0 ^ 2 ≤ 1 := by rw [← sq_abs (z 0)]; nlinarith only [hle1, abs_nonneg (z 0)]
    have habs_diff : |z 1 - q 1| < 5 * a := by
      have hhi : |z 1| < (1 - z 0 ^ 2) + 2 * a := by
        simpa [abs_of_nonneg (by linarith only [hz0_sq] : 0 ≤ 1 - z 0 ^ 2)] using hz1_hi
      have hlo : (1 - z 0 ^ 2) - 4 * a ≤ |z 1| := by linarith only [hlow]
      dsimp only [q, sgn]; split_ifs with h0
      · rw [abs_of_nonneg h0] at hhi hlo
        change |z 1 - 1 * (1 - z 0 ^ 2)| < 5 * a
        rw [abs_lt]; constructor <;> linarith only [hhi, hlo, hα]
      · push Not at h0
        rw [abs_of_neg h0] at hhi hlo
        change |z 1 - (-1) * (1 - z 0 ^ 2)| < 5 * a
        rw [abs_lt]; constructor <;> linarith only [hhi, hlo, hα]
    have hdist : dist z q = |z 1 - q 1| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : z 0 - q 0 = 0 := by simp [q]
      simp [PiLp.sub_apply, h0, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hdist]; linarith only [habs_diff, ha_eq, hr]
  · let sgn : ℝ := if 0 ≤ z 0 then 1 else -1
    let q : Euc 2 := WithLp.toLp 2 ![sgn, (0 : ℝ)]
    have hq_mem : q ∈ parabLensBdry2D := by
      refine ⟨by dsimp only [q, sgn]; split_ifs <;> simp, Or.inl ?_⟩
      dsimp only [q, sgn]; split_ifs <;> norm_num
    refine ⟨q, hq_mem, ?_⟩
    have hz0_sq : 1 < z 0 ^ 2 := by rw [← sq_abs (z 0)]; nlinarith only [hgt1]
    have hd0 : |z 0 - sgn| < 3 * a := by
      dsimp only [sgn]; split_ifs with h0
      · rw [abs_of_nonneg h0] at hgt1
        have : z 0 < 1 + 3 * a := by nlinarith only [hz0_hi, hgt1, hα]
        rw [abs_lt]; constructor <;> linarith only [this, hgt1, hα]
      · push Not at h0
        rw [abs_of_neg h0] at hgt1
        have : -z 0 < 1 + 3 * a := by nlinarith only [hz0_hi, hgt1, hα]
        rw [abs_lt]; constructor <;> linarith only [this, hgt1, hα]
    have hd1 : |z 1| < 5 * a := by
      have h21 := hz1_hi
      rw [abs_of_neg (by linarith only [hz0_sq] : 1 - z 0 ^ 2 < 0)] at h21
      linarith only [h21, hz0_hi]
    have hnsq : ‖z - q‖ ^ 2 < (6 * a) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, q, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have h1 : (z 0 - sgn) ^ 2 < (3 * a) ^ 2 := by rw [← sq_abs]; nlinarith only [hd0, abs_nonneg (z 0 - sgn)]
      have h2 : z 1 ^ 2 < (5 * a) ^ 2 := by rw [← sq_abs]; nlinarith only [hd1, abs_nonneg (z 1)]
      nlinarith only [h1, h2, hα]
    rw [dist_eq_norm]
    have hlt6 : ‖z - q‖ < 6 * a := by nlinarith only [hnsq, norm_nonneg (z - q), hα]
    linarith only [hlt6, ha_eq, hr]

/-- For `‖w‖ ≥ 3 / 128`, `close2Psi2 r_e w` lies within `r_e / 2` of `parabLensBdry2D`! -/
lemma close2Psi2_mem_thickening {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {w : Euc 2} (hw : 3 / 128 ≤ ‖w‖) :
    ∃ q ∈ parabLensBdry2D, dist (close2Psi2 r_e w) q < r_e / 2 := by
  obtain ⟨hα, hα_le, hα₂, hα₂_le, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  have ht_zout := close2Psi2_tStar_zout_ge hr hr4 hw
  generalize hzpre_def : close2Psi2Pre (close2Alpha r_e) w = zpre at ht_zout ⊢
  generalize hzout_def : close2OuterCompress (close2Alpha2 r_e) zpre = zout at ht_zout ⊢
  have hz_def : close2Psi2 r_e w =
      close2InnerPush (close2Delta0 r_e) close2T1 close2T2 (close2EpsIn r_e) zout := by
    unfold close2Psi2; rw [hzpre_def, hzout_def]
  rw [hz_def]
  generalize hz_eq_v : close2InnerPush (close2Delta0 r_e) close2T1 close2T2 (close2EpsIn r_e) zout = z
  have ht_z : 1 - close2EpsIn r_e ≤ close2TStar (close2Delta0 r_e) z := by
    rw [← hz_eq_v, close2TStar_close2InnerPush hδ0 hδ1 (by unfold close2T1; norm_num)
      (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1]
    exact (close2InnerH_ge_at_t2 (by unfold close2T1; norm_num)
      (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1).trans
      ((strictMono_close2InnerH (by unfold close2T1; norm_num)
        (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1).monotone ht_zout)
  have hlow : (1 - 2 * close2Delta0 r_e) * close2TStar (close2Delta0 r_e) z - close2Delta0 r_e ≤
      z 0 ^ 2 + |z 1| := by
    have hts_def : (1 - 2 * close2Delta0 r_e) * close2TStar (close2Delta0 r_e) z =
        (1 - close2Delta0 r_e) * z 0 ^ 2 +
          Real.sqrt (close2Delta0 r_e ^ 2 * z 0 ^ 4 + (1 - 2 * close2Delta0 r_e) * z 1 ^ 2) := by
      unfold close2TStar; exact mul_div_cancel₀ _ (by linarith only [hδ1])
    rw [hts_def]
    have hsqrt_le : Real.sqrt (close2Delta0 r_e ^ 2 * z 0 ^ 4 + (1 - 2 * close2Delta0 r_e) * z 1 ^ 2) ≤
        close2Delta0 r_e * z 0 ^ 2 + |z 1| := by
      refine (Real.sqrt_le_left (by positivity)).mpr ?_
      rw [add_sq, mul_pow, sq_abs]
      have h1 : 0 ≤ 2 * (close2Delta0 r_e * z 0 ^ 2) * |z 1| := by positivity
      have h2 : (1 - 2 * close2Delta0 r_e) * z 1 ^ 2 ≤ z 1 ^ 2 := by nlinarith only [hδ0, sq_nonneg (z 1)]
      linarith only [h1, h2]
    linarith only [hsqrt_le, hδ0]
  have hlow' : 1 - 4 * close2Alpha r_e ≤ z 0 ^ 2 + |z 1| := by
    have hlow_a : (1 - 2 * close2Alpha r_e) * close2TStar (close2Alpha r_e) z - close2Alpha r_e ≤
        z 0 ^ 2 + |z 1| := hlow
    have htz_a : 1 - close2Alpha r_e ≤ close2TStar (close2Alpha r_e) z := ht_z
    nlinarith only [hlow_a, htz_a, hα, hα_le]
  rcases lt_or_ge (close2TStar (close2Delta0 r_e) zout) 1 with hlt | hge
  · have htz_lt : close2TStar (close2Delta0 r_e) z < 1 := by
      rw [← hz_eq_v, close2TStar_close2InnerPush hδ0 hδ1 (by unfold close2T1; norm_num)
        (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1,
        ← close2InnerH_one (t₁ := close2T1) (t₂ := close2T2) (ε_in := close2EpsIn r_e)
          (by unfold close2T1; norm_num) (by unfold close2T1 close2T2; norm_num)
          (by unfold close2T2; norm_num) hε0 hε1]
      exact strictMono_close2InnerH (by unfold close2T1; norm_num)
        (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1 hlt
    obtain ⟨hz0, hzlo, hzhi⟩ := close2TStar_lt_one_imp_intLens hδ0 hδ1 htz_lt
    have hz0sq : z 0 ^ 2 < 1 := by rw [← sq_abs (z 0)]; nlinarith only [hz0, abs_nonneg (z 0)]
    have hz1abs : |z 1| < 1 - z 0 ^ 2 := abs_lt.mpr ⟨by linarith only [hzlo], by linarith only [hzhi]⟩
    refine close2Psi2_dist_of_bounds hr (by linarith only [hz0sq, hα]) ?_ hlow'
    rw [abs_of_pos (by linarith only [hz0sq] : 0 < 1 - z 0 ^ 2)]
    linarith only [hz1abs, hα]
  · have hz_eq : z = zout := by
      rw [← hz_eq_v]
      exact close2InnerPush_eq_self_of_ge_one (t₁ := close2T1) (t₂ := close2T2) hδ0 hδ1
        (by unfold close2T1; norm_num) (by unfold close2T1 close2T2; norm_num)
        (by unfold close2T2; norm_num) hε0 hε1 hge
    have hzout0 : zout 0 ^ 2 < 1 + 3 * close2Alpha r_e := by
      rw [← hzout_def]; change zpre 0 ^ 2 < _; rw [← hzpre_def]; exact close2Phi1_sq_lt hα (w 0)
    have hzout1 : |zout 1| < |1 - zout 0 ^ 2| + 2 * close2Alpha r_e := by
      have hsq : zout 1 ^ 2 < (1 - zout 0 ^ 2) ^ 2 + 3 * close2Alpha2 r_e := by
        rw [← hzout_def]; exact close2OuterCompress_sq_lt hα₂ zpre
      have hlt : zout 1 ^ 2 < (|1 - zout 0 ^ 2| + 2 * close2Alpha r_e) ^ 2 := by
        have h1 : (1 - zout 0 ^ 2) ^ 2 = |1 - zout 0 ^ 2| ^ 2 := (sq_abs _).symm
        have h2 : 3 * close2Alpha2 r_e < 4 * close2Alpha r_e ^ 2 := by
          unfold close2Alpha2 close2Alpha; nlinarith only [hr]
        nlinarith only [hsq, h1, h2, hα, abs_nonneg (1 - zout 0 ^ 2)]
      rw [← sq_abs (zout 1)] at hlt
      nlinarith only [hlt, hα, abs_nonneg (zout 1), abs_nonneg (1 - zout 0 ^ 2)]
    exact close2Psi2_dist_of_bounds hr (by rwa [hz_eq]) (by rwa [hz_eq]) hlow'

private def close2Euc4FstCLM : Euc4 →L[ℝ] Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cases
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))
      (fun _ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))))

private def close2Euc4SndCLM : Euc4 →L[ℝ] Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cases
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))
      (fun _ => EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))))

private lemma close2Euc4FstCLM_apply (x : Euc4) : close2Euc4FstCLM x = (euc4ToEuc2Prod x).1 := by
  ext i; fin_cases i <;> rfl

private lemma close2Euc4SndCLM_apply (x : Euc4) : close2Euc4SndCLM x = (euc4ToEuc2Prod x).2 := by
  ext i; fin_cases i <;> rfl

/-- The pre-`Psi2` 4D map sending handle coordinates `x = (u_h, v_h)` to straightened `(x₀, w₁, w₂, x₃)`! -/
def close2ToStraightW (x : Euc4) : Euc4 :=
  close2Straighten close2EtaH (mkEuc4
    (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
    (close2RadU (euc4ToEuc2Prod x).1 0)
    (close2RadU (euc4ToEuc2Prod x).1 1)
    (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1))

lemma contDiff_close2ToStraightW : ContDiff ℝ ∞ close2ToStraightW := by
  have hfst : ContDiff ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).1) := by
    rw [show (fun x : Euc4 => (euc4ToEuc2Prod x).1) = close2Euc4FstCLM from funext fun x => (close2Euc4FstCLM_apply x).symm]
    exact close2Euc4FstCLM.contDiff
  have hsnd : ContDiff ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).2) := by
    rw [show (fun x : Euc4 => (euc4ToEuc2Prod x).2) = close2Euc4SndCLM from funext fun x => (close2Euc4SndCLM_apply x).symm]
    exact close2Euc4SndCLM.contDiff
  have hu : ContDiff ℝ ∞ (fun x : Euc4 => close2RadU (euc4ToEuc2Prod x).1) :=
    contDiff_close2RadU.comp hfst
  have hv : ContDiff ℝ ∞ (fun x : Euc4 => close2RadV close2EtaH (euc4ToEuc2Prod x).2) :=
    (contDiff_close2RadV close2EtaH_pos (by linarith [close2EtaH_le_const])).comp hsnd
  have hp2 : ∀ i : Fin 2, ContDiff ℝ ∞ (fun z : Euc 2 => z i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (contDiff_close2Straighten close2EtaH_pos).comp
    (contDiff_mkEuc4 ((hp2 0).comp hv) ((hp2 0).comp hu) ((hp2 1).comp hu) ((hp2 1).comp hv))

lemma injective_close2ToStraightW : Function.Injective close2ToStraightW := by
  intro x₁ x₂ hEq
  have hst := injective_close2Straighten close2EtaH_pos (by linarith [close2EtaH_le_const]) hEq
  have hv_eq : close2RadV close2EtaH (euc4ToEuc2Prod x₁).2 = close2RadV close2EtaH (euc4ToEuc2Prod x₂).2 := by
    ext i; fin_cases i
    · simpa using congrArg (fun p : Euc4 => p 0) hst
    · simpa using congrArg (fun p : Euc4 => p 3) hst
  have hu_eq : close2RadU (euc4ToEuc2Prod x₁).1 = close2RadU (euc4ToEuc2Prod x₂).1 := by
    ext i; fin_cases i
    · simpa using congrArg (fun p : Euc4 => p 1) hst
    · simpa using congrArg (fun p : Euc4 => p 2) hst
  have hu := injective_close2RadU hu_eq
  have hv := injective_close2RadV close2EtaH_pos (by linarith [close2EtaH_le_const]) hv_eq
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod x₁, ← euc2ProdToEuc4_euc4ToEuc2Prod x₂,
    Prod.ext hu hv]

lemma bijective_fderiv_close2ToStraightW (x : Euc4) :
    Function.Bijective (fderiv ℝ close2ToStraightW x) := by
  let g : Euc4 → Euc4 := fun p =>
    mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod p).2 0)
      (close2RadU (euc4ToEuc2Prod p).1 0)
      (close2RadU (euc4ToEuc2Prod p).1 1)
      (close2RadV close2EtaH (euc4ToEuc2Prod p).2 1)
  have hg_cd : ContDiff ℝ ∞ g := by
    have hfst : ContDiff ℝ ∞ (fun p : Euc4 => (euc4ToEuc2Prod p).1) := by
      rw [show (fun p : Euc4 => (euc4ToEuc2Prod p).1) = close2Euc4FstCLM from funext fun p => (close2Euc4FstCLM_apply p).symm]
      exact close2Euc4FstCLM.contDiff
    have hsnd : ContDiff ℝ ∞ (fun p : Euc4 => (euc4ToEuc2Prod p).2) := by
      rw [show (fun p : Euc4 => (euc4ToEuc2Prod p).2) = close2Euc4SndCLM from funext fun p => (close2Euc4SndCLM_apply p).symm]
      exact close2Euc4SndCLM.contDiff
    have hu : ContDiff ℝ ∞ (fun p : Euc4 => close2RadU (euc4ToEuc2Prod p).1) :=
      contDiff_close2RadU.comp hfst
    have hv : ContDiff ℝ ∞ (fun p : Euc4 => close2RadV close2EtaH (euc4ToEuc2Prod p).2) :=
      (contDiff_close2RadV close2EtaH_pos (by linarith [close2EtaH_le_const])).comp hsnd
    have hp2 : ∀ i : Fin 2, ContDiff ℝ ∞ (fun z : Euc 2 => z i) :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact contDiff_mkEuc4 ((hp2 0).comp hv) ((hp2 0).comp hu) ((hp2 1).comp hu) ((hp2 1).comp hv)
  have hg_bij : Function.Bijective (fderiv ℝ g x) := by
    have hdiff := hg_cd.differentiable (by simp) x
    have hker : ∀ v : Euc4, fderiv ℝ g x v = 0 → v = 0 := by
      intro v hv
      have hfst_fd : HasFDerivAt (fun p : Euc4 => (euc4ToEuc2Prod p).1) close2Euc4FstCLM x := by
        rw [show (fun p : Euc4 => (euc4ToEuc2Prod p).1) = close2Euc4FstCLM from funext fun p => (close2Euc4FstCLM_apply p).symm]
        exact close2Euc4FstCLM.hasFDerivAt
      have hsnd_fd : HasFDerivAt (fun p : Euc4 => (euc4ToEuc2Prod p).2) close2Euc4SndCLM x := by
        rw [show (fun p : Euc4 => (euc4ToEuc2Prod p).2) = close2Euc4SndCLM from funext fun p => (close2Euc4SndCLM_apply p).symm]
        exact close2Euc4SndCLM.hasFDerivAt
      have hu_fd := (contDiff_close2RadU.differentiable (by simp) (euc4ToEuc2Prod x).1).hasFDerivAt.comp x hfst_fd
      have hv_fd := ((contDiff_close2RadV close2EtaH_pos (by linarith [close2EtaH_le_const])).differentiable
        (by simp) (euc4ToEuc2Prod x).2).hasFDerivAt.comp x hsnd_fd
      have hcoord (i : Fin 2) :
          fderiv ℝ close2RadU (euc4ToEuc2Prod x).1 (euc4ToEuc2Prod v).1 i = 0 ∧
          fderiv ℝ (close2RadV close2EtaH) (euc4ToEuc2Prod x).2 (euc4ToEuc2Prod v).2 i = 0 := by
        fin_cases i
        · constructor
          · have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt).comp x hdiff.hasFDerivAt
            have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp x hu_fd
            simpa [hv, close2Euc4FstCLM_apply] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h1.unique h2)).symm
          · have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt).comp x hdiff.hasFDerivAt
            have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp x hv_fd
            simpa [hv, close2Euc4SndCLM_apply] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h1.unique h2)).symm
        · constructor
          · have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt).comp x hdiff.hasFDerivAt
            have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).comp x hu_fd
            simpa [hv, close2Euc4FstCLM_apply] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h1.unique h2)).symm
          · have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt).comp x hdiff.hasFDerivAt
            have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).comp x hv_fd
            simpa [hv, close2Euc4SndCLM_apply] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h1.unique h2)).symm
      have hu0 : fderiv ℝ close2RadU (euc4ToEuc2Prod x).1 (euc4ToEuc2Prod v).1 = 0 := by
        ext i; fin_cases i <;> [exact (hcoord 0).1; exact (hcoord 1).1]
      have hv0 : fderiv ℝ (close2RadV close2EtaH) (euc4ToEuc2Prod x).2 (euc4ToEuc2Prod v).2 = 0 := by
        ext i; fin_cases i <;> [exact (hcoord 0).2; exact (hcoord 1).2]
      have hvu : (euc4ToEuc2Prod v).1 = 0 :=
        (bijective_fderiv_close2RadU _).1 (by rw [hu0, map_zero])
      have hvv : (euc4ToEuc2Prod v).2 = 0 :=
        (bijective_fderiv_close2RadV close2EtaH_pos (by linarith [close2EtaH_le_const]) _).1
          (by rw [hv0, map_zero])
      have hp0 : euc4ToEuc2Prod v = (0, 0) := Prod.ext hvu hvv
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod v, hp0]; ext i; fin_cases i <;> rfl
    have hinj : Function.Injective (fderiv ℝ g x) := fun v₁ v₂ hEq =>
      sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, hEq, sub_self]))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hcomp := ((contDiff_close2Straighten close2EtaH_pos).differentiable (by simp) (g x)).hasFDerivAt.comp x
    (hg_cd.differentiable (by simp) x).hasFDerivAt
  rw [show close2ToStraightW = close2Straighten close2EtaH ∘ g from rfl, hcomp.fderiv]
  exact (bijective_fderiv_close2Straighten close2EtaH_pos (by linarith [close2EtaH_le_const]) (g x)).comp hg_bij

/-- **Master 4D Smooth Collar Embedding `close2CollarEmbed r_e : Euc4 → Euc4`** (`0 < r_e ≤ 1/4`):
Global `C^∞` diffeomorphism of `Euc4` sending the open bidisc `close2BidiscDomain` into
`Metric.thickening r_e parabLens4D` and `{3/16 ≤ ‖u‖ < 5/4, ‖v‖ < 5/4}` into
`Metric.thickening r_e parabLensBdry4D`, with exact twisted-model sheet pullbacks! -/
def close2CollarEmbed (r_e : ℝ) (x : Euc4) : Euc4 :=
  mkEuc4 (close2SigmaV r_e * close2ToStraightW x 0)
    (close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 0)
    (close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 1)
    (close2SigmaV r_e * close2ToStraightW x 3)

/-- Open bidisc `{‖u‖ < 5/4, ‖v‖ < 5/4}` containing all of `handleToEuc4 '' StandardHandle`
and `boostAnnulusOpen (1/4)`. -/
def close2BidiscDomain : Set Euc4 :=
  {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod x).2‖ < 5 / 4}

/-- Open annular collar domain `{3/16 < ‖u‖ < 5/4, ‖v‖ < 5/4}` containing all of
`handleToEuc4 '' outerCollarAnnulus` and `boostAnnulusOpen (1/4)`. -/
def close2CollarDomain : Set Euc4 :=
  {x : Euc4 | 3 / 16 < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 5 / 4 ∧
    ‖(euc4ToEuc2Prod x).2‖ < 5 / 4}

lemma isOpen_close2BidiscDomain : IsOpen close2BidiscDomain :=
  (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_euc4ToEuc2Prod)) continuous_const)

lemma isOpen_close2CollarDomain : IsOpen close2CollarDomain :=
  (isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))).inter
    isOpen_close2BidiscDomain

lemma handleToEuc4_mem_close2BidiscDomain (p : StandardHandle) :
    handleToEuc4 p ∈ close2BidiscDomain := by
  refine ⟨?_, ?_⟩
  · rw [euc4ToEuc2Prod_handleToEuc4]; linarith [norm_le_one_of_closedD2 p.1]
  · rw [euc4ToEuc2Prod_handleToEuc4]; linarith [norm_le_one_of_closedD2 p.2]

lemma outerCollarAnnulus_mem_close2CollarDomain (p : outerCollarAnnulus) :
    handleToEuc4 p.1 ∈ close2CollarDomain := by
  refine ⟨?_, handleToEuc4_mem_close2BidiscDomain p.1⟩
  rw [euc4ToEuc2Prod_handleToEuc4]
  have hp : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
  linarith

lemma contDiff_close2CollarEmbed {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    ContDiff ℝ ∞ (close2CollarEmbed r_e) := by
  have hp4 : ∀ i : Fin 4, ContDiff ℝ ∞ (fun y : Euc4 => y i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hp2 : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y : Euc 2 => y i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hw2 : ContDiff ℝ ∞ (fun x : Euc4 => (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (hp4 1).comp contDiff_close2ToStraightW
      · exact (hp4 2).comp contDiff_close2ToStraightW)
  have hz2 : ContDiff ℝ ∞ (fun x : Euc4 => close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2])) :=
    (contDiff_close2Psi2 hr hr4).comp hw2
  exact contDiff_mkEuc4
    (contDiff_const.mul ((hp4 0).comp contDiff_close2ToStraightW))
    ((hp2 0).comp hz2) ((hp2 1).comp hz2)
    (contDiff_const.mul ((hp4 3).comp contDiff_close2ToStraightW))

lemma injective_close2CollarEmbed {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    Function.Injective (close2CollarEmbed r_e) := by
  intro x₁ x₂ hEq
  have hσ : close2SigmaV r_e ≠ 0 := (close2Params_pos hr hr4).2.2.2.2.2.2.2.2.ne'
  have h0 : close2ToStraightW x₁ 0 = close2ToStraightW x₂ 0 :=
    mul_left_cancel₀ hσ (by simpa [close2CollarEmbed] using congrArg (fun p : Euc4 => p 0) hEq)
  have h3 : close2ToStraightW x₁ 3 = close2ToStraightW x₂ 3 :=
    mul_left_cancel₀ hσ (by simpa [close2CollarEmbed] using congrArg (fun p : Euc4 => p 3) hEq)
  have hz2_eq : close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x₁ 1, close2ToStraightW x₁ 2]) =
      close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x₂ 1, close2ToStraightW x₂ 2]) := by
    ext i; fin_cases i
    · simpa [close2CollarEmbed] using congrArg (fun p : Euc4 => p 1) hEq
    · simpa [close2CollarEmbed] using congrArg (fun p : Euc4 => p 2) hEq
  have hw2_eq := injective_close2Psi2 hr hr4 hz2_eq
  have h1 : close2ToStraightW x₁ 1 = close2ToStraightW x₂ 1 := by
    simpa using congrArg (fun p : Euc 2 => p 0) hw2_eq
  have h2 : close2ToStraightW x₁ 2 = close2ToStraightW x₂ 2 := by
    simpa using congrArg (fun p : Euc 2 => p 1) hw2_eq
  exact injective_close2ToStraightW (euc4_ext h0 h1 h2 h3)

lemma bijective_fderiv_close2CollarEmbed {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) (x : Euc4) :
    Function.Bijective (fderiv ℝ (close2CollarEmbed r_e) x) := by
  let post : Euc4 → Euc4 := fun w4 =>
    let z2 := close2Psi2 r_e (WithLp.toLp 2 ![w4 1, w4 2])
    mkEuc4 (close2SigmaV r_e * w4 0) (z2 0) (z2 1) (close2SigmaV r_e * w4 3)
  have hpost_cd : ContDiff ℝ ∞ post := by
    have hp4 : ∀ i : Fin 4, ContDiff ℝ ∞ (fun y : Euc4 => y i) :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have hp2 : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y : Euc 2 => y i) :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have hw2 : ContDiff ℝ ∞ (fun w4 : Euc4 => (WithLp.toLp 2 ![w4 1, w4 2] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i; exact hp4 1; exact hp4 2)
    have hz2 := (contDiff_close2Psi2 hr hr4).comp hw2
    exact contDiff_mkEuc4 (contDiff_const.mul (hp4 0)) ((hp2 0).comp hz2) ((hp2 1).comp hz2)
      (contDiff_const.mul (hp4 3))
  have hpost_bij : Function.Bijective (fderiv ℝ post (close2ToStraightW x)) := by
    set w4 := close2ToStraightW x
    have hdiff := hpost_cd.differentiable (by simp) w4
    have hσ : close2SigmaV r_e ≠ 0 := (close2Params_pos hr hr4).2.2.2.2.2.2.2.2.ne'
    let π12 : Euc4 →L[ℝ] Euc 2 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi (Fin.cases
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))
          (fun _ => EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))))
    have hπ12_eq : ∀ y : Euc4, π12 y = WithLp.toLp 2 ![y 1, y 2] := fun y => by
      ext i; fin_cases i <;> rfl
    have hker : ∀ v : Euc4, fderiv ℝ post w4 v = 0 → v = 0 := by
      intro v hv
      have h0_fd1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt).comp w4 hdiff.hasFDerivAt
      have h0_fd2 : HasFDerivAt (fun y : Euc4 => post y 0)
          (close2SigmaV r_e • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) w4 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.const_mul (close2SigmaV r_e)
      have hv0 : v 0 = 0 := (mul_eq_zero.mp (by
        simpa [hv] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h0_fd1.unique h0_fd2)).symm)).resolve_left hσ
      have h3_fd1 := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt).comp w4 hdiff.hasFDerivAt
      have h3_fd2 : HasFDerivAt (fun y : Euc4 => post y 3)
          (close2SigmaV r_e • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) w4 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.const_mul (close2SigmaV r_e)
      have hv3 : v 3 = 0 := (mul_eq_zero.mp (by
        simpa [hv] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h3_fd1.unique h3_fd2)).symm)).resolve_left hσ
      have hz2_fd := ((contDiff_close2Psi2 hr hr4).differentiable (by simp) (π12 w4)).hasFDerivAt.comp w4 π12.hasFDerivAt
      have h12_0 : (fderiv ℝ (close2Psi2 r_e) (π12 w4) (π12 v)) = 0 := by
        ext i; fin_cases i
        · have ha := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt).comp w4 hdiff.hasFDerivAt
          have hb := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp w4 hz2_fd
          have ha' := ha.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
            change post y 1 = close2Psi2 r_e (π12 y) 0; rw [hπ12_eq]; rfl)
          simpa [hv] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (ha'.unique hb)).symm
        · have ha := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt).comp w4 hdiff.hasFDerivAt
          have hb := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).comp w4 hz2_fd
          have ha' := ha.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
            change post y 2 = close2Psi2 r_e (π12 y) 1; rw [hπ12_eq]; rfl)
          simpa [hv] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (ha'.unique hb)).symm
      have hπv : π12 v = 0 := (bijective_fderiv_close2Psi2 hr hr4 (π12 w4)).1 (by rw [h12_0, map_zero])
      have hv1 : v 1 = 0 := by simpa [hπ12_eq] using congrArg (fun p : Euc 2 => p 0) hπv
      have hv2 : v 2 = 0 := by simpa [hπ12_eq] using congrArg (fun p : Euc 2 => p 1) hπv
      exact euc4_ext hv0 hv1 hv2 hv3
    have hinj : Function.Injective (fderiv ℝ post w4) := fun v₁ v₂ hEq =>
      sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, hEq, sub_self]))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hcomp := (hpost_cd.differentiable (by simp) _).hasFDerivAt.comp x
    (contDiff_close2ToStraightW.differentiable (by simp) x).hasFDerivAt
  rw [show close2CollarEmbed r_e = post ∘ close2ToStraightW from rfl, hcomp.fderiv]
  exact hpost_bij.comp (bijective_fderiv_close2ToStraightW x)

/-- On `close2CollarDomain`, `close2CollarEmbed r_e` lands strictly inside `Metric.thickening r_e parabLensBdry4D`! -/
lemma close2CollarEmbed_mem_thickening {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {x : Euc4} (hx : x ∈ close2CollarDomain) :
    close2CollarEmbed r_e x ∈ Metric.thickening r_e parabLensBdry4D := by
  have hu_ge : 3 / 128 ≤ ‖close2RadU (euc4ToEuc2Prod x).1‖ :=
    norm_close2RadU_quarter_ge (le_of_lt hx.1)
  set w4 := close2ToStraightW x
  have hw2_ge : 3 / 128 ≤ ‖(WithLp.toLp 2 ![w4 1, w4 2] : Euc 2)‖ := by
    have hsh := (close2Straighten_maps_shell close2EtaH_pos (by linarith [close2EtaH_le_const])
      (r₁ := 3 / 128) (r₂ := max 9 (‖close2RadU (euc4ToEuc2Prod x).1‖ + 1))
      (by norm_num) (by norm_num) (le_max_left _ _)
      (mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
        (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
        (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1))).mpr
    have hy_sq : close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 =
        ‖close2RadU (euc4ToEuc2Prod x).1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hmem : (3 / 128 : ℝ) ^ 2 ≤ w4 1 ^ 2 + w4 2 ^ 2 := (hsh ⟨by
      simpa [hy_sq] using show (3 / 128 : ℝ) ^ 2 ≤ ‖close2RadU (euc4ToEuc2Prod x).1‖ ^ 2 by nlinarith,
      by
        have hlt : ‖close2RadU (euc4ToEuc2Prod x).1‖ ≤ max 9 (‖close2RadU (euc4ToEuc2Prod x).1‖ + 1) :=
          le_trans (by linarith) (le_max_right _ _)
        simpa [hy_sq] using show ‖close2RadU (euc4ToEuc2Prod x).1‖ ^ 2 ≤ _ ^ 2 by
          nlinarith [norm_nonneg (close2RadU (euc4ToEuc2Prod x).1)]⟩).1
    have hnsq : ‖(WithLp.toLp 2 ![w4 1, w4 2] : Euc 2)‖ ^ 2 = w4 1 ^ 2 + w4 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![w4 1, w4 2] : Euc 2)]
  obtain ⟨q2, hq2, hdist2⟩ := close2Psi2_mem_thickening hr hr4 hw2_ge
  let q4 : Euc4 := mkEuc4 0 (q2 0) (q2 1) 0
  have hq4_mem : q4 ∈ parabLensBdry4D := ⟨rfl, rfl, hq2.1, hq2.2⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨q4, hq4_mem, ?_⟩
  have hvr_le : ‖close2RadV close2EtaH (euc4ToEuc2Prod x).2‖ < 25 / 2 := by
    unfold close2RadV
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one
      (close2RadVFactor_pos_le close2EtaH_pos (by linarith [close2EtaH_le_const])).1)]
    have hf := (close2RadVFactor_pos_le close2EtaH_pos (by linarith [close2EtaH_le_const])
      (s := ‖(euc4ToEuc2Prod x).2‖ ^ 2)).2
    have hv := hx.2.2
    nlinarith [norm_nonneg (euc4ToEuc2Prod x).2]
  have h03_sq : (close2SigmaV r_e * w4 0) ^ 2 + (close2SigmaV r_e * w4 3) ^ 2 < (r_e / 4) ^ 2 := by
    have hsq : w4 0 ^ 2 + w4 3 ^ 2 = ‖close2RadV close2EtaH (euc4ToEuc2Prod x).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [w4, close2ToStraightW, close2Straighten, Real.norm_eq_abs, sq_abs]
    have hsum : (close2SigmaV r_e * w4 0) ^ 2 + (close2SigmaV r_e * w4 3) ^ 2 =
        close2SigmaV r_e ^ 2 * ‖close2RadV close2EtaH (euc4ToEuc2Prod x).2‖ ^ 2 := by
      rw [← hsq]; ring
    rw [hsum]; unfold close2SigmaV
    have hsq_lt : ‖close2RadV close2EtaH (euc4ToEuc2Prod x).2‖ ^ 2 < (25 / 2 : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (close2RadV close2EtaH (euc4ToEuc2Prod x).2)]
    nlinarith [sq_pos_of_pos hr]
  have h12_sq : (close2CollarEmbed r_e x 1 - q4 1) ^ 2 + (close2CollarEmbed r_e x 2 - q4 2) ^ 2 < (r_e / 2) ^ 2 := by
    have h2eq : (close2CollarEmbed r_e x 1 - q4 1) ^ 2 + (close2CollarEmbed r_e x 2 - q4 2) ^ 2 =
        dist (close2Psi2 r_e (WithLp.toLp 2 ![w4 1, w4 2])) q2 ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [close2CollarEmbed, q4, w4, Real.norm_eq_abs, sq_abs]
    rw [h2eq]; nlinarith [dist_nonneg (x := close2Psi2 r_e (WithLp.toLp 2 ![w4 1, w4 2])) (y := q2)]
  rw [dist_eq_norm]
  have hnsq : ‖close2CollarEmbed r_e x - q4‖ ^ 2 < r_e ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h0eq : close2CollarEmbed r_e x 0 - q4 0 = close2SigmaV r_e * w4 0 := by simp [close2CollarEmbed, q4, w4]
    have h3eq : close2CollarEmbed r_e x 3 - q4 3 = close2SigmaV r_e * w4 3 := by simp [close2CollarEmbed, q4, w4]
    rw [h0eq, h3eq]; nlinarith
  nlinarith [norm_nonneg (close2CollarEmbed r_e x - q4)]

/-- Exact sheet characterizations for `close2CollarEmbed r_e`! -/
lemma close2CollarEmbed_mem_parabSheetG_iff {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) (x : Euc4) :
    close2CollarEmbed r_e x ∈ Set.range parabSheetG ↔
      (euc4ToEuc2Prod x).2 1 = 0 ∧ close2ToStraightW x 2 = close2G0 (close2ToStraightW x 1) := by
  have hσ : close2SigmaV r_e ≠ 0 := (close2Params_pos hr hr4).2.2.2.2.2.2.2.2.ne'
  have hxG : ∀ z : Euc4, z ∈ Set.range parabSheetG ↔ z 3 = 0 ∧ z 2 = 1 - z 1 ^ 2 := fun z => by
    constructor
    · rintro ⟨p, hp⟩; rw [← hp]; exact ⟨rfl, rfl⟩
    · rintro ⟨h3, h2⟩; exact ⟨WithLp.toLp 2 ![z 0, z 1], by ext i; fin_cases i <;> simp [parabSheetG, h3, h2]⟩
  rw [hxG]
  have h3_iff : close2CollarEmbed r_e x 3 = 0 ↔ (euc4ToEuc2Prod x).2 1 = 0 := by
    change close2SigmaV r_e * close2RadV close2EtaH (euc4ToEuc2Prod x).2 1 = 0 ↔ _
    rw [mul_eq_zero, or_iff_right hσ]
    exact close2RadV_coord_eq_zero_iff close2EtaH_pos (by linarith [close2EtaH_le_const]) _ 1
  have h2_iff := close2Psi2_mem_sheetG_iff hr hr4 (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2])
  exact and_congr h3_iff h2_iff

lemma close2CollarEmbed_mem_parabSheetF_iff {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) (x : Euc4) :
    close2CollarEmbed r_e x ∈ Set.range parabSheetF ↔
      (euc4ToEuc2Prod x).2 0 = 0 ∧ close2ToStraightW x 2 = -1 / 2 := by
  have hσ : close2SigmaV r_e ≠ 0 := (close2Params_pos hr hr4).2.2.2.2.2.2.2.2.ne'
  have hxF : ∀ z : Euc4, z ∈ Set.range parabSheetF ↔ z 0 = 0 ∧ z 2 = z 1 ^ 2 - 1 := fun z => by
    constructor
    · rintro ⟨p, hp⟩; rw [← hp]; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h2⟩; exact ⟨WithLp.toLp 2 ![z 1, z 3], by ext i; fin_cases i <;> simp [parabSheetF, h0, h2]⟩
  rw [hxF]
  have h0_iff : close2CollarEmbed r_e x 0 = 0 ↔ (euc4ToEuc2Prod x).2 0 = 0 := by
    change close2SigmaV r_e * close2RadV close2EtaH (euc4ToEuc2Prod x).2 0 = 0 ↔ _
    rw [mul_eq_zero, or_iff_right hσ]
    exact close2RadV_coord_eq_zero_iff close2EtaH_pos (by linarith [close2EtaH_le_const]) _ 0
  have h2_iff := close2Psi2_mem_sheetF_iff hr hr4 (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2])
  exact and_congr h0_iff h2_iff

/-- **Inner-half avoidance**: on `{‖u‖ ≤ 1/2, ‖v‖ ≤ 1}`, `close2CollarEmbed r_e` avoids
`parabSheetF ∪ parabSheetG`, and on `{‖u‖ ≤ 1/2, v = 0}` lands strictly inside `parabLensInt4D`! -/
lemma close2CollarEmbed_inner_disj_sheets {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {x : Euc4} (hu : ‖(euc4ToEuc2Prod x).1‖ ≤ 1 / 2) :
    close2CollarEmbed r_e x ∉ Set.range parabSheetF ∪ Set.range parabSheetG := by
  have hy_le : ‖close2RadU (euc4ToEuc2Prod x).1‖ ≤ 1 / 8 := norm_close2RadU_le_iff_half.mpr hu
  have hfix : close2ToStraightW x = mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
      (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
      (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1) := by
    refine close2Straighten_eq_self_of_norm_le ?_
    have hsq : close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 =
        ‖close2RadU (euc4ToEuc2Prod x).1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have h1 : (mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
        (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
        (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1)) 1 = close2RadU (euc4ToEuc2Prod x).1 0 := rfl
    have h2 : (mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
        (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
        (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1)) 2 = close2RadU (euc4ToEuc2Prod x).1 1 := rfl
    rw [h1, h2, hsq]
    nlinarith only [hy_le, norm_nonneg (close2RadU (euc4ToEuc2Prod x).1)]
  have hw2_eq : (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2) =
      close2RadU (euc4ToEuc2Prod x).1 := by
    ext i; fin_cases i <;> simp [hfix]
  obtain ⟨_, hlo, hhi⟩ := close2Psi2_inner_mem_intLens hr hr4 hy_le
  rintro (hF | hG)
  · rcases hF with ⟨p, hp⟩
    have h2 : close2CollarEmbed r_e x 2 = close2CollarEmbed r_e x 1 ^ 2 - 1 := by rw [← hp]; rfl
    change close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 1 =
      close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 0 ^ 2 - 1 at h2
    rw [hw2_eq] at h2; linarith
  · rcases hG with ⟨p, hp⟩
    have h2 : close2CollarEmbed r_e x 2 = 1 - close2CollarEmbed r_e x 1 ^ 2 := by rw [← hp]; rfl
    change close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 1 =
      1 - close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 0 ^ 2 at h2
    rw [hw2_eq] at h2; linarith

lemma close2CollarEmbed_inner_core_mem_parabLens4D {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {u : Euc 2} (hu : ‖u‖ ≤ 1 / 2) :
    close2CollarEmbed r_e (euc2ProdToEuc4 (u, 0)) ∈ parabLens4D := by
  have hy_le : ‖close2RadU u‖ ≤ 1 / 8 := norm_close2RadU_le_iff_half.mpr hu
  have hv0 : close2RadV close2EtaH 0 = 0 := by simp [close2RadV]
  have hfix : close2ToStraightW (euc2ProdToEuc4 (u, 0)) =
      mkEuc4 0 (close2RadU u 0) (close2RadU u 1) 0 := by
    unfold close2ToStraightW
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hv0]
    simpa using close2Straighten_eq_self_of_x0_zero (η := close2EtaH) close2EtaH_pos
      (by linarith [close2EtaH_le_const]) (y := mkEuc4 0 (close2RadU u 0) (close2RadU u 1) 0) rfl
  have hw2_eq : (WithLp.toLp 2 ![close2ToStraightW (euc2ProdToEuc4 (u, 0)) 1,
      close2ToStraightW (euc2ProdToEuc4 (u, 0)) 2] : Euc 2) = close2RadU u := by
    ext i; fin_cases i <;> simp [hfix]
  obtain ⟨h0, hlo, hhi⟩ := close2Psi2_inner_mem_intLens hr hr4 hy_le
  refine ⟨by simp [close2CollarEmbed, hfix], by simp [close2CollarEmbed, hfix], ?_, ?_, ?_⟩
  · change |close2Psi2 r_e _ 0| ≤ 1; rw [hw2_eq]; exact h0.le
  · change close2Psi2 r_e _ 0 ^ 2 - 1 ≤ close2Psi2 r_e _ 1; rw [hw2_eq]; exact hlo.le
  · change close2Psi2 r_e _ 1 ≤ 1 - close2Psi2 r_e _ 0 ^ 2; rw [hw2_eq]; exact hhi.le

/-! ## Section 4: Exact Twisted-Model Pullback & Double-Point Theorems -/

section TwistedModelMatch

private lemma twistedCollarDomain_handle_bounds {x : Euc4} (hx : x ∈ twistedWhitneyCollarDomain) :
    let h := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)
    1 / 2 < ‖(h.1 : Euc 2)‖ ∧ ‖(h.1 : Euc 2)‖ < 56 / 57 ∧ ‖(h.2 : Euc 2)‖ < 4 / 5 := by
  have hx_ball : ‖x‖ < 4 := mem_ball_zero_iff.mp hx.1
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 16 := by
    rw [← norm_sq_euc4]; nlinarith [norm_nonneg x]
  have htw_lo : -1 ≤ twistedHeightThin (x 0) := by
    unfold twistedHeightThin
    have h1 : min (1 : ℝ) (max 0 (8 * (|x 0| - 1 / 8))) ≤ 1 := min_le_left _ _
    linarith
  have htw_hi : twistedHeightThin (x 0) ≤ 3 / 2 := twistedHeightThin_le_three_halves (x 0)
  have hu_raw_sq : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖ ^ 2 < 56 ^ 2 := by
    have h1 : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖ ^ 2 =
        (8 * x 1) ^ 2 + (8 * (x 2 - twistedHeightThin (x 0))) ^ 2 :=
      norm_u_twistedWhitneyModelThin_symm_sq x
    rw [h1]
    have hx1_le : x 1 ^ 2 < 16 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
    have hx2_abs : |x 2| < 4 := by
      have : x 2 ^ 2 < 16 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 2)]
    have hdiff : (x 2 - twistedHeightThin (x 0)) ^ 2 < (11 / 2 : ℝ) ^ 2 := by
      have hab : |x 2 - twistedHeightThin (x 0)| < 11 / 2 := by
        rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hx2_abs).1, (abs_lt.mp hx2_abs).2]
      rw [← sq_abs]; nlinarith [abs_nonneg (x 2 - twistedHeightThin (x 0))]
    nlinarith
  have hu_raw_lt : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖ < 56 := by
    nlinarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1]
  have hv_raw_lt : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖ < 4 := by
    have hsq : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖ ^ 2 = x 0 ^ 2 + x 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖x 0‖ ^ 2 + ‖x 3‖ ^ 2 = _
      simp [Real.norm_eq_abs, sq_abs]
    have : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖ ^ 2 < 4 ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    nlinarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2]
  have hu_gt : 1 / 2 < ‖(Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)).1.1‖ :=
    handle_u_norm_gt_half_of_one_lt hx.2
  have hu_lt : ‖(Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)).1.1‖ < 56 / 57 := by
    rw [handle_u_norm_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hv_lt : ‖(Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)).2.1‖ < 4 / 5 := by
    change ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖)⁻¹ •
      (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖ < 4 / 5
    have hpos : 0 < 1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖ := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), ← div_eq_inv_mul,
      div_lt_div_iff₀ hpos (by norm_num)]
    linarith
  exact ⟨hu_gt, hu_lt, hv_lt⟩

/-- **Double-point exact hit**: `fingerPosPt` maps to `(0, 1, 0, 0)` and `fingerNegPt` maps to `(0, -1, 0, 0)`! -/
theorem close2CollarEmbed_doublePoints {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    close2CollarEmbed r_e (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm fingerPosPt))) =
      mkEuc4 0 1 0 0 ∧
    close2CollarEmbed r_e (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm fingerNegPt))) =
      mkEuc4 0 (-1) 0 0 := by
  have haux : ∀ s : Bool,
      let pt : Euc4 := mkEuc4 0 (if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2)) 1 0
      close2CollarEmbed r_e (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm pt))) =
        mkEuc4 0 (if s then 1 else -1) 0 0 := by
    intro s pt
    have hpt_mem : pt ∈ twistedWhitneyCollarDomain := by
      cases s
      · exact twistedWhitneyModel_doublePoints.2
      · exact twistedWhitneyModel_doublePoints.1
    obtain ⟨hu_lo, hu_hi, _⟩ := twistedCollarDomain_handle_bounds hpt_mem
    set h := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm pt)
    have hv_zero : (h.2 : Euc 2) = 0 := by
      ext i; fin_cases i
      · change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).2‖)⁻¹ * (0 : ℝ) = 0; ring
      · change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).2‖)⁻¹ * (0 : ℝ) = 0; ring
    have hu_exact : close2RadU (h.1 : Euc 2) =
        WithLp.toLp 2 ![if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2), -1 / 2] := by
      rw [close2RadU_eq_exact (by nlinarith) (by unfold close2RadUA; nlinarith)]
      set u_raw := (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1
      have h1sub : 1 - ‖(h.1 : Euc 2)‖ = (1 + ‖u_raw‖)⁻¹ := by
        have hdiv := handle_u_norm_eq_div (twistedWhitneyModel.symm pt)
        change 1 - ‖(h.1 : Euc 2)‖ = _
        rw [hdiv]; field_simp [(by positivity : 1 + ‖u_raw‖ ≠ 0)]; ring
      have hsmul : ((1 / 8 : ℝ) * (1 - ‖(h.1 : Euc 2)‖)⁻¹) • (h.1 : Euc 2) = (1 / 8 : ℝ) • u_raw := by
        rw [h1sub, inv_inv]
        change ((1 / 8 : ℝ) * (1 + ‖u_raw‖)) • ((1 + ‖u_raw‖)⁻¹ • u_raw) = _
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      rw [hsmul]
      have htw0 : twistedHeightThin 0 = 3 / 2 :=
        twistedHeightThin_eq_three_halves_of_abs_le (by norm_num)
      ext i; fin_cases i
      · change (1 / 8 : ℝ) * (8 * (if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2))) =
            (if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2)); ring
      · change (1 / 8 : ℝ) * (8 * (1 - twistedHeightThin 0)) = -1 / 2
        rw [htw0]; norm_num
    have hw4_eq : close2ToStraightW (handleToEuc4 h) =
        mkEuc4 0 (if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2)) (-1 / 2) 0 := by
      unfold close2ToStraightW
      rw [euc4ToEuc2Prod_handleToEuc4, hv_zero, hu_exact]
      have hrv0 : close2RadV close2EtaH 0 = 0 := by simp [close2RadV]
      rw [hrv0]
      simpa using close2Straighten_eq_self_of_x0_zero close2EtaH_pos (by linarith [close2EtaH_le_const])
        (y := mkEuc4 0 (if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2)) (-1 / 2) 0) rfl
    unfold close2CollarEmbed
    rw [hw4_eq]
    have hpsi := close2Psi2_dp hr hr4 s
    have hw2_eq : (WithLp.toLp 2 ![mkEuc4 0 (if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2)) (-1 / 2) 0 1,
        mkEuc4 0 (if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2)) (-1 / 2) 0 2] : Euc 2) =
        WithLp.toLp 2 ![if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2), -1 / 2] := by
      ext i; fin_cases i <;> simp
    rw [hw2_eq, hpsi]
    apply euc4_ext <;> simp
  exact ⟨haux true, haux false⟩

/-- **Twisted-model Sheet F pullback (`stationary_sheet` core)**:
If `x ∈ twistedWhitneyCollarDomain` maps into `Set.range parabSheetF`, then `x ∈ modelSheetB ⊂ thickModelSheetB`! -/
theorem close2CollarEmbed_pullback_sheetF {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {x : Euc4} (hx : x ∈ twistedWhitneyCollarDomain)
    (hF : close2CollarEmbed r_e (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x))) ∈
      Set.range parabSheetF) :
    x ∈ thickModelSheetB := by
  obtain ⟨hu_lo, hu_hi, _⟩ := twistedCollarDomain_handle_bounds hx
  set h := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)
  rw [close2CollarEmbed_mem_parabSheetF_iff hr hr4, euc4ToEuc2Prod_handleToEuc4] at hF
  obtain ⟨hv0, hw2⟩ := hF
  have hx0 : x 0 = 0 := by
    change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖)⁻¹ * x 0 = 0 at hv0
    exact (mul_eq_zero.mp hv0).resolve_left (inv_ne_zero (by positivity))
  have hvr0 : close2RadV close2EtaH (h.2 : Euc 2) 0 = 0 :=
    (close2RadV_coord_eq_zero_iff close2EtaH_pos (by linarith [close2EtaH_le_const]) _ 0).mpr hv0
  have hst_fix : close2ToStraightW (handleToEuc4 h) =
      mkEuc4 0 (close2RadU (h.1 : Euc 2) 0) (close2RadU (h.1 : Euc 2) 1)
        (close2RadV close2EtaH (h.2 : Euc 2) 1) := by
    unfold close2ToStraightW
    rw [euc4ToEuc2Prod_handleToEuc4, hvr0]
    exact close2Straighten_eq_self_of_x0_zero close2EtaH_pos (by linarith [close2EtaH_le_const]) rfl
  rw [hst_fix] at hw2
  change close2RadU (h.1 : Euc 2) 1 = -1 / 2 at hw2
  have hu_exact : close2RadU (h.1 : Euc 2) =
      ((1 / 8 : ℝ) * (1 - ‖(h.1 : Euc 2)‖)⁻¹) • (h.1 : Euc 2) :=
    close2RadU_eq_exact (by nlinarith) (by unfold close2RadUA; nlinarith)
  set u_raw := (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1
  have h1sub : 1 - ‖(h.1 : Euc 2)‖ = (1 + ‖u_raw‖)⁻¹ := by
    have hdiv := handle_u_norm_eq_div (twistedWhitneyModel.symm x)
    change 1 - ‖(h.1 : Euc 2)‖ = _; rw [hdiv]; field_simp [(by positivity : 1 + ‖u_raw‖ ≠ 0)]; ring
  have hu_raw_eq : close2RadU (h.1 : Euc 2) = (1 / 8 : ℝ) • u_raw := by
    rw [hu_exact, h1sub, inv_inv]
    change ((1 / 8 : ℝ) * (1 + ‖u_raw‖)) • ((1 + ‖u_raw‖)⁻¹ • u_raw) = _
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  rw [hu_raw_eq] at hw2
  have htw0 : twistedHeightThin (x 0) = 3 / 2 := by
    rw [hx0]; exact twistedHeightThin_eq_three_halves_of_abs_le (by norm_num)
  have hx2_eq : x 2 = 1 := by
    change (1 / 8 : ℝ) * (8 * (x 2 - twistedHeightThin (x 0))) = -1 / 2 at hw2
    rw [htw0] at hw2; linarith
  show |x 2 - 1| < 1 / 4
  rw [hx2_eq, sub_self, abs_zero]; norm_num

/-- **Twisted-model Sheet G pullback (`moving_sheet` core)**:
If `x ∈ twistedWhitneyCollarDomain` maps into `Set.range parabSheetG`, then `x ∈ thickModelSheetA'`! -/
theorem close2CollarEmbed_pullback_sheetG {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {x : Euc4} (hx : x ∈ twistedWhitneyCollarDomain)
    (hG : close2CollarEmbed r_e (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x))) ∈
      Set.range parabSheetG) :
    x ∈ thickModelSheetA' := by
  obtain ⟨hu_lo, hu_hi, hv_hi⟩ := twistedCollarDomain_handle_bounds hx
  set h := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)
  rw [close2CollarEmbed_mem_parabSheetG_iff hr hr4, euc4ToEuc2Prod_handleToEuc4] at hG
  obtain ⟨hv1, hw2⟩ := hG
  have hx3 : x 3 = 0 := by
    change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖)⁻¹ * x 3 = 0 at hv1
    exact (mul_eq_zero.mp hv1).resolve_left (inv_ne_zero (by positivity))
  -- Compute exact `close2RadU h.1 = (x 1, x 2 - twistedHeightThin (x 0))`:
  set u_raw := (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1
  have hu_raw_eq : close2RadU (h.1 : Euc 2) = (1 / 8 : ℝ) • u_raw := by
    rw [close2RadU_eq_exact (by nlinarith) (by unfold close2RadUA; nlinarith)]
    have h1sub : 1 - ‖(h.1 : Euc 2)‖ = (1 + ‖u_raw‖)⁻¹ := by
      have hdiv := handle_u_norm_eq_div (twistedWhitneyModel.symm x)
      change 1 - ‖(h.1 : Euc 2)‖ = _; rw [hdiv]; field_simp [(by positivity : 1 + ‖u_raw‖ ≠ 0)]; ring
    rw [h1sub, inv_inv]
    change ((1 / 8 : ℝ) * (1 + ‖u_raw‖)) • ((1 + ‖u_raw‖)⁻¹ • u_raw) = _
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hy1_eq : close2RadU (h.1 : Euc 2) 0 = x 1 := by
    rw [hu_raw_eq]; change (1 / 8 : ℝ) * (8 * x 1) = x 1; ring
  have hy2_eq : close2RadU (h.1 : Euc 2) 1 = x 2 - twistedHeightThin (x 0) := by
    rw [hu_raw_eq]; change (1 / 8 : ℝ) * (8 * (x 2 - twistedHeightThin (x 0))) = _; ring
  -- Since `x ∈ Metric.ball 0 4`, `x 1 ^ 2 ≤ 16 ≤ 63`, so `close2StraightenW2` is strictly monotone
  -- and maps `close2G close2EtaH x₀' (x 1)` to `close2G0 (x 1)`!
  set x₀' := close2RadV close2EtaH (h.2 : Euc 2) 0
  have hx_ball : ‖x‖ < 4 := mem_ball_zero_iff.mp hx.1
  have hx1_sq : x 1 ^ 2 ≤ 63 := by
    have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 16 := by
      rw [← norm_sq_euc4]; nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hst_eq : close2StraightenW2 close2EtaH x₀' (x 1) (x 2 - twistedHeightThin (x 0)) =
      close2StraightenW2 close2EtaH x₀' (x 1) (close2G close2EtaH x₀' (x 1)) := by
    rw [close2StraightenW2_straightens close2EtaH_pos (by linarith [close2EtaH_le_const]) hx1_sq]
    simpa [close2ToStraightW, close2Straighten, euc4ToEuc2Prod_handleToEuc4, hy1_eq, hy2_eq, x₀'] using hw2
  have hy2_eq_G : x 2 - twistedHeightThin (x 0) = close2G close2EtaH x₀' (x 1) := by
    have hden_pos : 0 < 4 - close2FenceL (x 1) := by linarith [(close2FenceL_bounds (x 1)).2]
    unfold close2StraightenW2 close2StraightenW2Gen at hst_eq
    have hmul : (4 - close2FenceL (x 1)) *
        close2ShiftIter close2ShiftN (close2StraightenStep close2EtaH x₀' (x 1))
          ((x 2 - twistedHeightThin (x 0) - close2FenceL (x 1)) / (4 - close2FenceL (x 1))) =
        (4 - close2FenceL (x 1)) *
        close2ShiftIter close2ShiftN (close2StraightenStep close2EtaH x₀' (x 1))
          ((close2G close2EtaH x₀' (x 1) - close2FenceL (x 1)) / (4 - close2FenceL (x 1))) := by linarith
    have hiter := mul_left_cancel₀ hden_pos.ne' hmul
    have hu := (strictMono_close2ShiftIter close2ShiftN
      (abs_close2StraightenStep_le close2EtaH_pos (by linarith [close2EtaH_le_const]))).injective hiter
    have := div_left_inj' hden_pos.ne' |>.mp hu
    linarith
  -- Bound `|x₀' - x 0| ≤ 30 * close2EtaH`:
  have hx0_diff : |x₀' - x 0| ≤ 30 * close2EtaH := by
    set v_raw := (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2
    have hv_exact : (1 - ‖(h.2 : Euc 2)‖)⁻¹ • (h.2 : Euc 2) = v_raw := by
      have hdiv : ‖(h.2 : Euc 2)‖ = ‖v_raw‖ / (1 + ‖v_raw‖) := by
        change ‖(1 + ‖v_raw‖)⁻¹ • v_raw‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul]
      have h1sub : 1 - ‖(h.2 : Euc 2)‖ = (1 + ‖v_raw‖)⁻¹ := by
        rw [hdiv]; field_simp [(by positivity : 1 + ‖v_raw‖ ≠ 0)]; ring
      rw [h1sub, inv_inv]
      change (1 + ‖v_raw‖) • ((1 + ‖v_raw‖)⁻¹ • v_raw) = v_raw
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    have happrox := close2RadV_approx close2EtaH_pos (by linarith [close2EtaH_le_const]) hv_hi.le
    rw [hv_exact] at happrox
    have hcoord : |close2RadV close2EtaH (h.2 : Euc 2) 0 - v_raw 0| ≤
        ‖close2RadV close2EtaH (h.2 : Euc 2) - v_raw‖ := by
      simpa using PiLp.norm_apply_le (close2RadV close2EtaH (h.2 : Euc 2) - v_raw) (0 : Fin 2)
    exact hcoord.trans happrox
  -- Now bound `|x 2 - 2 * st(1 - (x 0^2 + x 1^2))| < close2DeltaA`!
  -- Using Lipschitz bounds: `|st'(t)| ≤ 10`, `|x₀' + x 0| ≤ 9`, `|h_η(x₀') - twistedHeight(x 0)| ≤ 25 η + 20 * 30 η`:
  have htw_lip : |twistedHeightThin x₀' - twistedHeightThin (x 0)| ≤ 20 * |x₀' - x 0| := by
    unfold twistedHeightThin
    have h1 : ∀ a b : ℝ, |min (1 : ℝ) (max 0 (8 * (|a| - 1 / 8))) - min 1 (max 0 (8 * (|b| - 1 / 8)))| ≤
        8 * |a - b| := fun a b => by
      have ha : |max (0 : ℝ) (8 * (|a| - 1 / 8)) - max 0 (8 * (|b| - 1 / 8))| ≤
          |8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8)| := by
        rw [abs_le]; rcases le_or_gt 0 (8 * (|a| - 1 / 8)) with h1 | h1 <;>
          rcases le_or_gt 0 (8 * (|b| - 1 / 8)) with h2 | h2
        · rw [max_eq_right h1, max_eq_right h2]; exact abs_le.mp le_rfl
        · rw [max_eq_right h1, max_eq_left h2.le]; constructor <;>
            linarith [le_abs_self (8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8)),
              neg_le_abs (8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8))]
        · rw [max_eq_left h1.le, max_eq_right h2]; constructor <;>
            linarith [le_abs_self (8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8)),
              neg_le_abs (8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8))]
        · rw [max_eq_left h1.le, max_eq_left h2.le]; simp [abs_nonneg]
      have hm : |min (1 : ℝ) (max 0 (8 * (|a| - 1 / 8))) - min 1 (max 0 (8 * (|b| - 1 / 8)))| ≤
          |max (0 : ℝ) (8 * (|a| - 1 / 8)) - max 0 (8 * (|b| - 1 / 8))| := by
        rw [abs_le]; rcases le_or_gt 1 (max (0 : ℝ) (8 * (|a| - 1 / 8))) with h1 | h1 <;>
          rcases le_or_gt 1 (max (0 : ℝ) (8 * (|b| - 1 / 8))) with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2]; simp [abs_nonneg]
        · rw [min_eq_left h1, min_eq_right h2.le]; constructor <;>
            linarith [le_abs_self (max (0 : ℝ) (8 * (|a| - 1 / 8)) - max 0 (8 * (|b| - 1 / 8))),
              neg_le_abs (max (0 : ℝ) (8 * (|a| - 1 / 8)) - max 0 (8 * (|b| - 1 / 8)))]
        · rw [min_eq_right h1.le, min_eq_left h2]; constructor <;>
            linarith [le_abs_self (max (0 : ℝ) (8 * (|a| - 1 / 8)) - max 0 (8 * (|b| - 1 / 8))),
              neg_le_abs (max (0 : ℝ) (8 * (|a| - 1 / 8)) - max 0 (8 * (|b| - 1 / 8)))]
        · rw [min_eq_right h1.le, min_eq_right h2.le]; exact abs_le.mp le_rfl
      have h8 : |8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8)| ≤ 8 * |a - b| := by
        rw [show 8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8) = 8 * (|a| - |b|) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (by norm_num)
      exact (hm.trans ha).trans h8
    have hEq : (3 / 2 - 5 / 2 * min 1 (max 0 (8 * (|x₀'| - 1 / 8)))) -
        (3 / 2 - 5 / 2 * min 1 (max 0 (8 * (|x 0| - 1 / 8)))) =
        -(5 / 2) * (min 1 (max 0 (8 * (|x₀'| - 1 / 8))) - min 1 (max 0 (8 * (|x 0| - 1 / 8)))) := by ring
    rw [hEq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
    linarith [h1 x₀' (x 0)]
  have hst_lip : |Real.smoothTransition (1 - (x₀' ^ 2 + x 1 ^ 2)) -
      Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))| ≤ 10 * |x₀' ^ 2 - x 0 ^ 2| := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := Real.smoothTransition) (s := Set.univ) (C := 10)
      (fun t _ => ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t))
      (fun t _ => by simpa [Real.norm_eq_abs] using abs_deriv_smoothTransition_le t)
      convex_univ (mem_univ (1 - (x 0 ^ 2 + x 1 ^ 2))) (mem_univ (1 - (x₀' ^ 2 + x 1 ^ 2)))
    simp only [Real.norm_eq_abs] at hmv
    have harg : (1 - (x₀' ^ 2 + x 1 ^ 2)) - (1 - (x 0 ^ 2 + x 1 ^ 2)) = -(x₀' ^ 2 - x 0 ^ 2) := by ring
    rw [harg, abs_neg] at hmv
    exact hmv
  have hx0_abs : |x 0| < 4 := by
    have hsq : x 0 ^ 2 < 16 := by
      have : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 16 := by
        rw [← norm_sq_euc4]; nlinarith [norm_nonneg x]
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    rw [← sq_abs] at hsq; nlinarith [abs_nonneg (x 0)]
  have hsum_le : |x₀' + x 0| ≤ 9 := by
    have htri := abs_add_le (x₀' - x 0) (2 * x 0)
    rw [show x₀' - x 0 + 2 * x 0 = x₀' + x 0 by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith [close2EtaH_le_const]
  have hsq_diff : |x₀' ^ 2 - x 0 ^ 2| ≤ 270 * close2EtaH := by
    rw [show x₀' ^ 2 - x 0 ^ 2 = (x₀' - x 0) * (x₀' + x 0) by ring, abs_mul]
    calc |x₀' - x 0| * |x₀' + x 0| ≤ (30 * close2EtaH) * 9 :=
          mul_le_mul hx0_diff hsum_le (abs_nonneg _) (by linarith [close2EtaH_pos])
      _ = 270 * close2EtaH := by ring
  have hh_diff : |close2SmoothHeight close2EtaH x₀' - twistedHeightThin (x 0)| ≤ 625 * close2EtaH := by
    have h1 := (close2SmoothHeight_bounds close2EtaH_pos (by linarith [close2EtaH_le_const]) (t := x₀')).2.2
    have htri := abs_add_le (close2SmoothHeight close2EtaH x₀' - twistedHeightThin x₀')
      (twistedHeightThin x₀' - twistedHeightThin (x 0))
    rw [sub_add_sub_cancel] at htri
    linarith
  have hx2_err : |x 2 - 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))| < close2DeltaA := by
    have hEq : x 2 - 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) =
        2 * (Real.smoothTransition (1 - (x₀' ^ 2 + x 1 ^ 2)) -
          Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))) -
        (close2SmoothHeight close2EtaH x₀' - twistedHeightThin (x 0)) := by
      unfold close2G at hy2_eq_G; linarith
    rw [hEq]
    have htri := abs_sub (2 * (Real.smoothTransition (1 - (x₀' ^ 2 + x 1 ^ 2)) -
      Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))))
      (close2SmoothHeight close2EtaH x₀' - twistedHeightThin (x 0))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    have hle : |2 * (Real.smoothTransition (1 - (x₀' ^ 2 + x 1 ^ 2)) -
        Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))) -
        (close2SmoothHeight close2EtaH x₀' - twistedHeightThin (x 0))| ≤ 6025 * close2EtaH := by
      linarith
    have hlt : 6025 * close2EtaH < close2DeltaA := by
      have h1 := close2EtaH_le_delta
      have h2 := close2DeltaA_pos
      linarith
    exact lt_of_le_of_lt hle hlt
  -- Project `x` to `y_K = (x 0, x 1, 2 * st(1 - (x 0^2 + x 1^2)), 0) ∈ close2ModelKA`!
  -- Wait: check if `y_K ∈ Metric.closedBall 0 4`!
  -- Note `‖x‖ < 4` and `x 2` differs from `y_K 2` by `< close2DeltaA`!
  -- Wait: what if `‖x‖ = 3.999` and `y_K 2 > x 2` so `‖y_K‖ > 4`?!
  -- Check `y_K 2 = 2 * st(1 - (x 0^2 + x 1^2))`!
  -- If `x 0^2 + x 1^2 ≥ 1`: then `y_K 2 = 0`, so `‖y_K‖² = x 0^2 + x 1^2 ≤ ‖x‖² < 16` → `y_K ∈ closedBall 0 4`!
  -- If `x 0^2 + x 1^2 < 1`: then `y_K 2 ∈ [0, 2]`, so `‖y_K‖² = x 0^2 + x 1^2 + y_K 2 ^ 2 < 1 + 4 = 5 < 16` → `y_K ∈ closedBall 0 4`!!
  let yK : Euc4 := mkEuc4 (x 0) (x 1) (2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))) 0
  have hyK_mem : yK ∈ close2ModelKA := by
    refine ⟨?_, by simp [yK], by simp [yK]⟩
    rw [mem_closedBall_zero_iff]
    have hnsq : ‖yK‖ ^ 2 ≤ 16 := by
      rw [norm_sq_euc4]
      have hy0 : yK 0 = x 0 := rfl
      have hy1 : yK 1 = x 1 := rfl
      have hy2 : yK 2 = 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) := rfl
      have hy3 : yK 3 = 0 := rfl
      rw [hy0, hy1, hy2, hy3]
      by_cases h1 : 1 ≤ x 0 ^ 2 + x 1 ^ 2
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h1])]
        have hxsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 16 := by
          rw [← norm_sq_euc4]; nlinarith only [hx_ball, norm_nonneg x]
        nlinarith only [hxsq, sq_nonneg (x 2), sq_nonneg (x 3)]
      · push Not at h1
        have hst0 := Real.smoothTransition.nonneg (1 - (x 0 ^ 2 + x 1 ^ 2))
        have hst1 := Real.smoothTransition.le_one (1 - (x 0 ^ 2 + x 1 ^ 2))
        nlinarith only [h1, hst0, hst1]
    nlinarith only [hnsq, norm_nonneg yK]
  have hdist : dist x yK < close2DeltaA := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    have hy0 : yK 0 = x 0 := rfl
    have hy1 : yK 1 = x 1 := rfl
    have hy2 : yK 2 = 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) := rfl
    have hy3 : yK 3 = 0 := rfl
    simp only [PiLp.sub_apply, hy0, hy1, hy2, hy3, sub_self, hx3, Real.norm_eq_abs, abs_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero, sq_abs,
      Real.sqrt_sq_eq_abs]
    exact hx2_err
  exact thickening_close2DeltaA_subset (Metric.mem_thickening_iff.mpr ⟨yK, hyK_mem, hdist⟩)

end TwistedModelMatch

end CompositeCollarEmbed

end Poincare4DModern.Core
