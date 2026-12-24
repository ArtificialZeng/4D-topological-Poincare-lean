import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_01B_Psi2AndCollarEmbed4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_BoostRelativeExcision4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Close2 Step 1D: Exact 2-Step Polar Excision Homeomorphism for `close2CollarEmbed`

Constructs the explicit homeomorphism
  `close2ExcisionHomeo : boostAnnulusOpen (1 / 8) ≃ₜ a4CubeOpen (1 + 1 / 8)`
for the global `C^∞` diffeomorphism `close2CollarEmbed r_e : Euc4 → Euc4` (for every
`0 < r_e ≤ 1 / 4`), mapping:
1. `boostAnnulusBox` (`handleToEuc4 '' outerCollarClosedHalf = {1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`)
   EXACTLY onto `a4CubeBox 1`,
2. `close2CollarEmbed r_e ⁻¹' (Set.range parabSheetF ∪ Set.range parabSheetG)`
   EXACTLY onto `boostFlatObstacle 4` (INDEPENDENT of `r_e`!).

Together with `p1aRelativeCollarExcision_of_flatTransverseCharts_Boost`, this yields the
unconditional manifold-side relative collar excision constructor `close2_relativeCollarExcision`
for `P1ARelativeCollarExcision`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Analytic Bounds on `Real.smoothTransition` and `close2G0` -/

section SmoothTransitionAnalysis

private lemma smoothTransition_eq_exp_div {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Real.smoothTransition t =
      Real.exp (-t⁻¹) / (Real.exp (-t⁻¹) + Real.exp (-(1 - t)⁻¹)) := by
  unfold Real.smoothTransition
  have h1' : 0 < 1 - t := by linarith only [h1]
  simp only [expNegInvGlue, not_le.mpr h0, not_le.mpr h1', ↓reduceIte]

private lemma deriv_smoothTransition_eq {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    deriv Real.smoothTransition t =
      (Real.exp (-t⁻¹) * Real.exp (-(1 - t)⁻¹) /
        (Real.exp (-t⁻¹) + Real.exp (-(1 - t)⁻¹)) ^ 2) *
      (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) := by
  set a := Real.exp (-t⁻¹)
  set b := Real.exp (-(1 - t)⁻¹)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hev : Real.smoothTransition =ᶠ[𝓝 t]
      fun s => Real.exp (-s⁻¹) / (Real.exp (-s⁻¹) + Real.exp (-(1 - s)⁻¹)) := by
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨h0, h1⟩) fun s hs => ?_
    exact smoothTransition_eq_exp_div hs.1 hs.2
  have hda : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (a * t⁻¹ ^ 2) t := by
    have hinv : HasDerivAt (fun s : ℝ => -s⁻¹) (t⁻¹ ^ 2) t := by
      simpa using (hasDerivAt_inv h0.ne').fun_neg
    exact (Real.hasDerivAt_exp (-t⁻¹)).comp t hinv
  have hdb : HasDerivAt (fun s : ℝ => Real.exp (-(1 - s)⁻¹)) (-(b * (1 - t)⁻¹ ^ 2)) t := by
    have h1m : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hinv : HasDerivAt (fun s : ℝ => -(1 - s)⁻¹) (-(1 - t)⁻¹ ^ 2) t := by
      have h := (hasDerivAt_inv (by linarith only [h1] : 1 - t ≠ 0)).comp t h1m
      have h' : HasDerivAt (fun s : ℝ => (1 - s)⁻¹) ((1 - t)⁻¹ ^ 2) t := by
        rw [show (1 - t)⁻¹ ^ 2 = -((1 - t) ^ 2)⁻¹ * -1 by
          field_simp [(by linarith only [h1] : 1 - t ≠ 0)]]
        exact h
      simpa using h'.fun_neg
    rw [show -(b * (1 - t)⁻¹ ^ 2) = Real.exp (-(1 - t)⁻¹) * -(1 - t)⁻¹ ^ 2 by dsimp only [b]; ring]
    exact (Real.hasDerivAt_exp (-(1 - t)⁻¹)).comp t hinv
  have hdq := hda.fun_div (hda.fun_add hdb) (by positivity : a + b ≠ 0)
  rw [hev.deriv_eq, hdq.deriv]
  dsimp only [a, b]
  field_simp [(by positivity : Real.exp (-t⁻¹) + Real.exp (-(1 - t)⁻¹) ≠ 0)]
  ring

private lemma close2_smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have h := close2_smoothTransition_symm_add (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith only [h]

private lemma smoothTransition_gt_three_fourths {u : ℝ} (hu : 2 / 3 ≤ u) :
    3 / 4 < Real.smoothTransition u := by
  by_cases h1 : 1 ≤ u
  · rw [Real.smoothTransition.one_of_one_le h1]; norm_num
  · push Not at h1
    have h0 : 0 < u := by linarith only [hu]
    have h1u : 0 < 1 - u := by linarith only [h1]
    rw [smoothTransition_eq_exp_div h0 h1]
    set a := Real.exp (-u⁻¹)
    set b := Real.exp (-(1 - u)⁻¹)
    have ha : 0 < a := Real.exp_pos _
    have hb : 0 < b := Real.exp_pos _
    have hu_inv : u⁻¹ ≤ 3 / 2 := (inv_le_comm₀ h0 (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by linarith only [hu])
    have h1u_inv : (3 : ℝ) ≤ (1 - u)⁻¹ := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 3) h1u).mpr (by linarith only [hu])
    have hdiff : (3 / 2 : ℝ) ≤ (1 - u)⁻¹ - u⁻¹ := by linarith only [hu_inv, h1u_inv]
    have hexp32 : (3 : ℝ) < Real.exp (3 / 2) := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith only [hs]
    have hratio : 3 < a / b := by
      have heq : a / b = Real.exp ((1 - u)⁻¹ - u⁻¹) := by
        dsimp only [a, b]; rw [← Real.exp_sub]; congr 1; ring
      rw [heq]
      exact lt_of_lt_of_le hexp32 (Real.exp_le_exp.mpr hdiff)
    have h3b : 3 * b < a := (lt_div_iff₀ hb).mp hratio
    rw [lt_div_iff₀ (by linarith only [ha, hb])]
    linarith only [h3b]

private lemma smoothTransition_gt_seven_eighths {u : ℝ} (hu : 3 / 4 ≤ u) :
    7 / 8 < Real.smoothTransition u := by
  by_cases h1 : 1 ≤ u
  · rw [Real.smoothTransition.one_of_one_le h1]; norm_num
  · push Not at h1
    have h0 : 0 < u := by linarith only [hu]
    have h1u : 0 < 1 - u := by linarith only [h1]
    rw [smoothTransition_eq_exp_div h0 h1]
    set a := Real.exp (-u⁻¹)
    set b := Real.exp (-(1 - u)⁻¹)
    have ha : 0 < a := Real.exp_pos _
    have hb : 0 < b := Real.exp_pos _
    have hu_inv : u⁻¹ ≤ 4 / 3 := (inv_le_comm₀ h0 (by norm_num : (0 : ℝ) < 4 / 3)).mpr (by linarith only [hu])
    have h1u_inv : (4 : ℝ) ≤ (1 - u)⁻¹ := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) h1u).mpr (by linarith only [hu])
    have hdiff : (8 / 3 : ℝ) ≤ (1 - u)⁻¹ - u⁻¹ := by linarith only [hu_inv, h1u_inv]
    have hexp83 : (7 : ℝ) < Real.exp (8 / 3) := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 3) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith only [hs]
    have hratio : 7 < a / b := by
      have heq : a / b = Real.exp ((1 - u)⁻¹ - u⁻¹) := by
        dsimp only [a, b]; rw [← Real.exp_sub]; congr 1; ring
      rw [heq]
      exact lt_of_lt_of_le hexp83 (Real.exp_le_exp.mpr hdiff)
    have h7b : 7 * b < a := (lt_div_iff₀ hb).mp hratio
    rw [lt_div_iff₀ (by linarith only [ha, hb])]
    linarith only [h7b]

private lemma exp_three_halves_lt_five : Real.exp (3 / 2) < 5 := by
  have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8)) := by
    have := Real.add_one_le_exp (-(1 / 8 : ℝ)); linarith only [this]
  have hmul : Real.exp (1 / 8) * Real.exp (-(1 / 8)) = 1 := by
    rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp (1 / 8) := Real.exp_pos _
  have h8 : Real.exp (1 / 8) ≤ 8 / 7 := by nlinarith only [h1, hmul, hp]
  have h12 : Real.exp (3 / 2) = Real.exp (1 / 8) ^ 12 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h12]
  calc Real.exp (1 / 8) ^ 12 ≤ (8 / 7 : ℝ) ^ 12 := pow_le_pow_left₀ hp.le h8 12
    _ < 5 := by norm_num

private lemma deriv_smoothTransition_ge_mid {u : ℝ} (hlo : 1 / 2 ≤ u) (hhi : u ≤ 2 / 3) :
    125 / 144 ≤ deriv Real.smoothTransition u := by
  have h0 : 0 < u := by linarith only [hlo]
  have h1 : u < 1 := by linarith only [hhi]
  have h1u : 0 < 1 - u := by linarith only [h1]
  rw [deriv_smoothTransition_eq h0 h1]
  set a := Real.exp (-u⁻¹)
  set b := Real.exp (-(1 - u)⁻¹)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hu_ge : (3 / 2 : ℝ) ≤ u⁻¹ := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 2) h0).mpr (by linarith only [hhi])
  have hu_le : u⁻¹ ≤ 2 := (inv_le_comm₀ h0 (by norm_num : (0 : ℝ) < 2)).mpr (by linarith only [hlo])
  have h1u_ge : (2 : ℝ) ≤ (1 - u)⁻¹ := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) h1u).mpr (by linarith only [hlo])
  have h1u_le : (1 - u)⁻¹ ≤ 3 := (inv_le_comm₀ h1u (by norm_num : (0 : ℝ) < 3)).mpr (by linarith only [hhi])
  have hsum_inv : (25 / 4 : ℝ) ≤ u⁻¹ ^ 2 + (1 - u)⁻¹ ^ 2 := by nlinarith only [hu_ge, h1u_ge]
  have hba : b ≤ a := Real.exp_le_exp.mpr (by linarith only [hu_le, h1u_ge])
  have ha5b : a ≤ 5 * b := by
    have hdiv : a / b = Real.exp ((1 - u)⁻¹ - u⁻¹) := by
      dsimp only [a, b]; rw [← Real.exp_sub]; congr 1; ring
    have hlt : a / b ≤ 5 := by
      rw [hdiv]
      exact (Real.exp_le_exp.mpr (by linarith only [h1u_le, hu_ge])).trans exp_three_halves_lt_five.le
    exact (div_le_iff₀ hb).mp hlt
  have hfrac : (5 / 36 : ℝ) ≤ a * b / (a + b) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hba, ha5b, ha, hb]
  nlinarith only [hfrac, hsum_inv]

private lemma deriv_smoothTransition_ge_mid_symm {u : ℝ} (hlo : 1 / 3 ≤ u) (hhi : u ≤ 1 / 2) :
    125 / 144 ≤ deriv Real.smoothTransition u := by
  have h1lo : 1 / 2 ≤ 1 - u := by linarith only [hhi]
  have h1hi : 1 - u ≤ 2 / 3 := by linarith only [hlo]
  have hsymm : deriv Real.smoothTransition u = deriv Real.smoothTransition (1 - u) := by
    have h0 : 0 < u := by linarith only [hlo]
    have h1 : u < 1 := by linarith only [hhi]
    rw [deriv_smoothTransition_eq h0 h1,
      deriv_smoothTransition_eq (by linarith only [h1]) (by linarith only [h0])]
    have hsub : 1 - (1 - u) = u := by ring
    rw [hsub]; ring
  rw [hsymm]
  exact deriv_smoothTransition_ge_mid h1lo h1hi

private lemma smoothTransition_le_linear_half {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    Real.smoothTransition u ≤ 3 / 8 + u / 4 := by
  by_cases h3 : u ≤ 1 / 3
  · have hsym := close2_smoothTransition_symm_add u
    have hgt := smoothTransition_gt_three_fourths (u := 1 - u) (by linarith only [h3])
    linarith only [hsym, hgt, h0]
  · push Not at h3
    let f : ℝ → ℝ := fun t => Real.smoothTransition t - (3 / 8 + t / 4)
    have hf_diff : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), DifferentiableAt ℝ f t := fun t _ =>
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).sub
        ((differentiableAt_const _).add ((differentiableAt_id).div_const 4))
    have hf_mono : MonotoneOn f (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hf_diff t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hf_diff t (interior_subset ht)).differentiableWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      have hdt : HasDerivAt f (deriv Real.smoothTransition t - 1 / 4) t := by
        have hd1 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
        have hd2 : HasDerivAt (fun s : ℝ => (3 / 8 : ℝ) + s / 4) (1 / 4) t := by
          simpa using (hasDerivAt_const t (3 / 8 : ℝ)).fun_add ((hasDerivAt_id t).div_const 4)
        exact hd1.fun_sub hd2
      rw [hdt.deriv]
      linarith only [deriv_smoothTransition_ge_mid_symm ht.1.le ht.2.le]
    have hle := hf_mono ⟨h3.le, h1⟩ ⟨by norm_num, le_rfl⟩ h1
    have hf_half : f (1 / 2) = 0 := by
      dsimp only [f]; rw [close2_smoothTransition_half]; norm_num
    dsimp only [f] at hle hf_half
    linarith only [hle, hf_half]

lemma close2G0_even (w : ℝ) : close2G0 (-w) = close2G0 w := by
  unfold close2G0; rw [neg_sq]

lemma close2G0_zero : close2G0 0 = 1 / 2 := by
  unfold close2G0
  rw [show (1 : ℝ) - 0 ^ 2 = 1 by norm_num, Real.smoothTransition.one_of_one_le le_rfl]
  norm_num

lemma close2G0_sqrt_half : close2G0 (Real.sqrt (1 / 2)) = -1 / 2 := by
  unfold close2G0
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, close2_smoothTransition_half]
  norm_num

lemma close2G0_eq_neg_three_halves {w : ℝ} (hw : 1 ≤ w ^ 2) : close2G0 w = -3 / 2 := by
  unfold close2G0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hw])]
  norm_num

lemma close2G0_antitoneOn : AntitoneOn close2G0 (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  unfold close2G0
  have hle : 1 - b ^ 2 ≤ 1 - a ^ 2 := by nlinarith only [ha', hb', hab]
  have hst := Real.smoothTransition.monotone hle
  linarith only [hst]

lemma close2G0_rad_sq_gt (w : ℝ) : 1 / 16 < w ^ 2 + close2G0 w ^ 2 := by
  by_cases hw : w ^ 2 ≤ 1 / 4
  · have hst := smoothTransition_gt_seven_eighths (u := 1 - w ^ 2) (by linarith only [hw])
    have hg : 1 / 4 < close2G0 w := by unfold close2G0; linarith only [hst]
    nlinarith only [hg, sq_nonneg w]
  · push Not at hw
    nlinarith only [hw, sq_nonneg (close2G0 w)]

lemma close2G0_rad_pos (w : ℝ) : 0 < Real.sqrt (w ^ 2 + close2G0 w ^ 2) :=
  Real.sqrt_pos.mpr (lt_trans (by norm_num) (close2G0_rad_sq_gt w))

lemma close2G0_rad_gt_quarter (w : ℝ) : 1 / 4 < Real.sqrt (w ^ 2 + close2G0 w ^ 2) := by
  have h := close2G0_rad_sq_gt w
  have h0 : 0 < Real.sqrt (w ^ 2 + close2G0 w ^ 2) := close2G0_rad_pos w
  have hsq : Real.sqrt (w ^ 2 + close2G0 w ^ 2) ^ 2 = w ^ 2 + close2G0 w ^ 2 :=
    Real.sq_sqrt (by linarith only [h])
  nlinarith only [h, h0, hsq]

end SmoothTransitionAnalysis

/-! ## Section 2: Critical Angle, Top Arc `close2STop`, and Lens Radius `close2RhoLens` -/

section LensRadiusModel

/-- Critical sine value `-1 / √3` at the double-point corners `(±1/√2, -1/2)` in `w`-space. -/
def close2SCrit : ℝ := -1 / Real.sqrt 3

lemma close2SCrit_bounds : -1 < close2SCrit ∧ close2SCrit < 0 := by
  unfold close2SCrit
  have h3 : (1 : ℝ) < Real.sqrt 3 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [hsq, Real.sqrt_nonneg 3]
  have h3p : 0 < Real.sqrt 3 := by linarith only [h3]
  constructor
  · rw [lt_div_iff₀ h3p]; linarith only [h3]
  · exact div_neg_of_neg_of_pos (by norm_num) h3p

lemma close2SCrit_sq : close2SCrit ^ 2 = 1 / 3 := by
  unfold close2SCrit
  rw [div_pow, neg_sq, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Polar sine along the top lens arc `w₁ = close2G0 w₀` for `w₀ ≥ 0`. -/
def close2STop (w₀ : ℝ) : ℝ :=
  close2G0 w₀ / Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2)

lemma continuous_close2STop : Continuous close2STop := by
  unfold close2STop
  refine contDiff_close2G0.continuous.div ?_ (fun w => (close2G0_rad_pos w).ne')
  exact Real.continuous_sqrt.comp ((continuous_id.pow 2).add (contDiff_close2G0.continuous.pow 2))

lemma close2STop_zero : close2STop 0 = 1 := by
  unfold close2STop
  rw [close2G0_zero]
  have h : Real.sqrt ((0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) = 1 / 2 := by
    rw [show (0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [h]; norm_num

lemma close2STop_sqrt_half : close2STop (Real.sqrt (1 / 2)) = close2SCrit := by
  unfold close2STop close2SCrit
  rw [close2G0_sqrt_half, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h : Real.sqrt ((1 / 2 : ℝ) + (-1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show (1 / 2 : ℝ) + (-1 / 2 : ℝ) ^ 2 = 3 / 4 by ring, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [h]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']

/-- Strict monotonicity of `close2STop` on `[0, √(1/2)]`. -/
theorem strictAntiOn_close2STop : StrictAntiOn close2STop (Set.Icc 0 (Real.sqrt (1 / 2))) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_close2STop.continuousOn ?_
  intro w hw
  rw [interior_Icc] at hw
  have hw0 : 0 < w := hw.1
  have hwhi : w < Real.sqrt (1 / 2) := hw.2
  have hw_sq : w ^ 2 < 1 / 2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith only [hw0, hwhi, hsq, Real.sqrt_nonneg (1 / 2)]
  set u := 1 - w ^ 2
  have hu_lo : 1 / 2 < u := by dsimp only [u]; linarith only [hw_sq]
  have hu_hi : u < 1 := by dsimp only [u]; nlinarith only [hw0]
  have hg_hd : HasDerivAt close2G0 (-4 * w * deriv Real.smoothTransition u) w := by
    have hst := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt
    have h1m : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * w) w := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * w) w := by
        simpa using (hasDerivAt_pow 2 w)
      have h := (hasDerivAt_const w (1 : ℝ)).fun_sub hsq
      rw [show (0 : ℝ) - 2 * w = -2 * w by ring] at h
      exact h
    have hcomp := (hst.comp w h1m).const_mul 2
    have hsub := hcomp.fun_sub (hasDerivAt_const w (3 / 2 : ℝ))
    rw [show 2 * (deriv Real.smoothTransition u * (-2 * w)) - 0 =
      -4 * w * deriv Real.smoothTransition u by ring] at hsub
    exact hsub
  set rsq := w ^ 2 + close2G0 w ^ 2
  have hrsq_pos : 0 < rsq := lt_trans (by norm_num) (close2G0_rad_sq_gt w)
  set r := Real.sqrt rsq
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrsq_pos
  have hr_sq : r ^ 2 = rsq := Real.sq_sqrt hrsq_pos.le
  have hrsq_hd : HasDerivAt (fun t : ℝ => t ^ 2 + close2G0 t ^ 2)
      (2 * w + 2 * close2G0 w * (-4 * w * deriv Real.smoothTransition u)) w := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
    have h2 : HasDerivAt (fun t : ℝ => close2G0 t ^ 2)
        (2 * close2G0 w * (-4 * w * deriv Real.smoothTransition u)) w := by
      have hm := hg_hd.fun_mul hg_hd
      have heq : (fun t : ℝ => close2G0 t * close2G0 t) = (fun t : ℝ => close2G0 t ^ 2) :=
        funext fun t => (sq (close2G0 t)).symm
      rw [heq] at hm
      have hval : (-4 * w * deriv Real.smoothTransition u) * close2G0 w +
          close2G0 w * (-4 * w * deriv Real.smoothTransition u) =
          2 * close2G0 w * (-4 * w * deriv Real.smoothTransition u) := by ring
      rwa [hval] at hm
    exact h1.fun_add h2
  have hr_hd : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + close2G0 t ^ 2))
      ((w + close2G0 w * (-4 * w * deriv Real.smoothTransition u)) / r) w := by
    have h := hrsq_hd.sqrt hrsq_pos.ne'
    have hEq : (2 * w + 2 * close2G0 w * (-4 * w * deriv Real.smoothTransition u)) / (2 * r) =
        (w + close2G0 w * (-4 * w * deriv Real.smoothTransition u)) / r := by
      field_simp [hr_pos.ne']
    rw [hEq] at h
    exact h
  have hs_hd := hg_hd.fun_div hr_hd hr_pos.ne'
  have hd_eq : deriv close2STop w =
      -w * (2 * Real.smoothTransition u - 3 / 2 + 4 * (1 - u) * deriv Real.smoothTransition u) /
        (r ^ 3) := by
    change deriv (fun y => close2G0 y / Real.sqrt (y ^ 2 + close2G0 y ^ 2)) w = _
    rw [hs_hd.deriv]
    have hnum : (-4 * w * deriv Real.smoothTransition u) * r -
        close2G0 w * ((w + close2G0 w * (-4 * w * deriv Real.smoothTransition u)) / r) =
        -w * (2 * Real.smoothTransition u - 3 / 2 + 4 * (1 - u) * deriv Real.smoothTransition u) / r := by
      have h1u : 1 - u = w ^ 2 := by dsimp only [u]; ring
      rw [h1u]
      change (-4 * w * deriv Real.smoothTransition u) * r -
          close2G0 w * ((w + close2G0 w * (-4 * w * deriv Real.smoothTransition u)) / r) =
          -w * (2 * Real.smoothTransition u - 3 / 2 + 4 * w ^ 2 * deriv Real.smoothTransition u) / r
      have hG0 : close2G0 w = 2 * Real.smoothTransition u - 3 / 2 := rfl
      field_simp [hr_pos.ne']
      rw [hr_sq]
      dsimp only [rsq]
      rw [hG0]
      ring
    change (-4 * w * deriv Real.smoothTransition u * r -
      close2G0 w * ((w + close2G0 w * (-4 * w * deriv Real.smoothTransition u)) / r)) / r ^ 2 = _
    rw [hnum]
    field_simp [hr_pos.ne']
  rw [hd_eq]
  have hpos_br : 0 < 2 * Real.smoothTransition u - 3 / 2 + 4 * (1 - u) * deriv Real.smoothTransition u := by
    by_cases h23 : 2 / 3 ≤ u
    · have hst := smoothTransition_gt_three_fourths h23
      have hd_nn : 0 ≤ deriv Real.smoothTransition u := by
        rw [deriv_smoothTransition_eq (by linarith only [hu_lo]) hu_hi]; positivity
      have h1u_nn : 0 ≤ 1 - u := by linarith only [hu_hi]
      nlinarith only [hst, hd_nn, h1u_nn]
    · push Not at h23
      have hst_ge : 1 / 2 ≤ Real.smoothTransition u := by
        rw [← close2_smoothTransition_half]
        exact Real.smoothTransition.monotone hu_lo.le
      have hd_ge : 125 / 144 ≤ deriv Real.smoothTransition u :=
        deriv_smoothTransition_ge_mid hu_lo.le h23.le
      have h1u_ge : 1 / 3 < 1 - u := by linarith only [h23]
      nlinarith only [hst_ge, hd_ge, h1u_ge]
  exact div_neg_of_neg_of_pos (by nlinarith only [hw0, hpos_br]) (by positivity)

private lemma close2STop_mapsTo :
    MapsTo close2STop (Set.Icc 0 (Real.sqrt (1 / 2))) (Set.Icc close2SCrit 1) := fun w hw =>
  ⟨close2STop_sqrt_half ▸ strictAntiOn_close2STop.antitoneOn hw
      ⟨Real.sqrt_nonneg _, le_rfl⟩ hw.2,
    close2STop_zero ▸ strictAntiOn_close2STop.antitoneOn ⟨le_rfl, Real.sqrt_nonneg _⟩ hw hw.1⟩

private lemma close2STop_surjOn :
    SurjOn close2STop (Set.Icc 0 (Real.sqrt (1 / 2))) (Set.Icc close2SCrit 1) := by
  intro s hs
  have hmem : s ∈ Set.Icc (close2STop (Real.sqrt (1 / 2))) (close2STop 0) := by
    rw [close2STop_sqrt_half, close2STop_zero]; exact hs
  exact intermediate_value_Icc' (Real.sqrt_nonneg _) continuous_close2STop.continuousOn hmem

/-- Homeomorphism `close2W0TopHomeo : [close2SCrit, 1] ≃ₜ [0, √(1/2)]` inverting `close2STop`. -/
def close2W0TopHomeo : Set.Icc close2SCrit 1 ≃ₜ Set.Icc 0 (Real.sqrt (1 / 2)) :=
  let e : Set.Icc 0 (Real.sqrt (1 / 2)) ≃ Set.Icc close2SCrit 1 :=
    Equiv.ofBijective (fun w => ⟨close2STop w.1, close2STop_mapsTo w.2⟩)
      ⟨fun a b hab => Subtype.ext (strictAntiOn_close2STop.injOn a.2 b.2 (congrArg Subtype.val hab)),
       fun y => by
         obtain ⟨w, hw, hEq⟩ := close2STop_surjOn y.2
         exact ⟨⟨w, hw⟩, Subtype.ext hEq⟩⟩
  have hcont : Continuous e :=
    Continuous.subtype_mk (continuous_close2STop.comp continuous_subtype_val) _
  (Continuous.homeoOfEquivCompactToT2 (f := e) hcont).symm

lemma close2STop_close2W0TopHomeo (s : Set.Icc close2SCrit 1) :
    close2STop (close2W0TopHomeo s).1 = s.1 := by
  have h := congrArg Subtype.val (close2W0TopHomeo.symm_apply_apply s)
  exact h

lemma close2W0TopHomeo_close2STop (w : Set.Icc 0 (Real.sqrt (1 / 2))) :
    (close2W0TopHomeo ⟨close2STop w.1, close2STop_mapsTo w.2⟩).1 = w.1 := by
  have h := congrArg Subtype.val (close2W0TopHomeo.apply_symm_apply w)
  exact h

lemma strictAnti_close2W0TopHomeo :
    StrictAnti (fun s : Set.Icc close2SCrit 1 => (close2W0TopHomeo s).1) := by
  intro s₁ s₂ hlt
  by_contra hle
  push Not at hle
  have hge := strictAntiOn_close2STop.antitoneOn (close2W0TopHomeo s₁).2 (close2W0TopHomeo s₂).2 hle
  rw [close2STop_close2W0TopHomeo, close2STop_close2W0TopHomeo] at hge
  exact not_lt_of_ge hge hlt

/-- Clamped version of `close2W0TopHomeo` defined continuously on all of `ℝ`. -/
def close2W0TopClamped (s : ℝ) : ℝ :=
  (close2W0TopHomeo ⟨max close2SCrit (min 1 s),
    le_max_left _ _,
    max_le (by linarith only [close2SCrit_bounds.2]) (min_le_left _ _)⟩).1

lemma continuous_close2W0TopClamped : Continuous close2W0TopClamped := by
  unfold close2W0TopClamped
  refine continuous_subtype_val.comp (close2W0TopHomeo.continuous.comp (Continuous.subtype_mk ?_ _))
  exact continuous_const.max (continuous_const.min continuous_id)

lemma close2W0TopClamped_mem (s : ℝ) : close2W0TopClamped s ∈ Set.Icc 0 (Real.sqrt (1 / 2)) :=
  (close2W0TopHomeo _).2

lemma close2STop_close2W0TopClamped {s : ℝ} (hlo : close2SCrit ≤ s) (hhi : s ≤ 1) :
    close2STop (close2W0TopClamped s) = s := by
  unfold close2W0TopClamped
  have hEq : max close2SCrit (min 1 s) = s := by
    rw [min_eq_right hhi, max_eq_right hlo]
  simpa [hEq] using close2STop_close2W0TopHomeo ⟨max close2SCrit (min 1 s),
    le_max_left _ _, max_le (by linarith only [close2SCrit_bounds.2]) (min_le_left _ _)⟩

lemma close2W0TopClamped_crit : close2W0TopClamped close2SCrit = Real.sqrt (1 / 2) := by
  have h1 := (close2STop_close2W0TopClamped le_rfl (by linarith only [close2SCrit_bounds.2])).trans
    close2STop_sqrt_half.symm
  exact strictAntiOn_close2STop.injOn (close2W0TopClamped_mem _) ⟨Real.sqrt_nonneg _, le_rfl⟩ h1

lemma close2W0TopClamped_close2STop {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ Real.sqrt (1 / 2)) :
    close2W0TopClamped (close2STop w) = w := by
  have hm := close2STop_mapsTo ⟨hw0, hw1⟩
  have h1 := close2STop_close2W0TopClamped hm.1 hm.2
  exact strictAntiOn_close2STop.injOn (close2W0TopClamped_mem _) ⟨hw0, hw1⟩ h1

/-- Polar radius `ρ_lens(s)` of the lens boundary `∂L` in `w`-space for `s ∈ [-1, 1]`. -/
def close2RhoLens (s : ℝ) : ℝ :=
  if s ≤ close2SCrit then -1 / (2 * s)
  else Real.sqrt (close2W0TopClamped s ^ 2 + close2G0 (close2W0TopClamped s) ^ 2)

lemma close2RhoLens_eq_top {s : ℝ} (hs : close2SCrit ≤ s) :
    close2RhoLens s = Real.sqrt (close2W0TopClamped s ^ 2 + close2G0 (close2W0TopClamped s) ^ 2) := by
  unfold close2RhoLens
  split_ifs with hle
  · have heq : s = close2SCrit := le_antisymm hle hs
    subst heq
    rw [close2W0TopClamped_crit, close2G0_sqrt_half, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsqrt : Real.sqrt ((1 / 2 : ℝ) + (-1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show (1 / 2 : ℝ) + (-1 / 2 : ℝ) ^ 2 = 3 / 4 by ring, Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hsqrt]; unfold close2SCrit
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  · rfl

lemma continuousOn_close2RhoLens : ContinuousOn close2RhoLens (Set.Icc (-1) 1) := by
  have hU : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1) close2SCrit ∪ Set.Icc close2SCrit 1 := by
    ext s; simp only [mem_union, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt s close2SCrit with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h.le, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans (by linarith only [close2SCrit_bounds.2])⟩
      · exact ⟨(by linarith only [close2SCrit_bounds.1] : (-1 : ℝ) ≤ close2SCrit).trans h1, h2⟩
  rw [hU]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine ContinuousOn.congr (f := fun s : ℝ => -1 / (2 * s)) ?_ (fun s hs => by
      unfold close2RhoLens; simp only [hs.2, ↓reduceIte])
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun s hs => by
      have : s < 0 := lt_of_le_of_lt hs.2 close2SCrit_bounds.2
      linarith only [this]
  · refine ContinuousOn.congr (f := fun s : ℝ =>
        Real.sqrt (close2W0TopClamped s ^ 2 + close2G0 (close2W0TopClamped s) ^ 2)) ?_
      (fun s hs => close2RhoLens_eq_top hs.1)
    exact (Real.continuous_sqrt.comp ((continuous_close2W0TopClamped.pow 2).add
      ((contDiff_close2G0.continuous.comp continuous_close2W0TopClamped).pow 2))).continuousOn

lemma close2RhoLens_bounds {s : ℝ} (hlo : -1 ≤ s) (hhi : s ≤ 1) :
    1 / 4 < close2RhoLens s ∧ close2RhoLens s ≤ Real.sqrt 3 / 2 := by
  by_cases hle : s ≤ close2SCrit
  · unfold close2RhoLens; rw [if_pos hle]
    have hs_neg : s < 0 := lt_of_le_of_lt hle close2SCrit_bounds.2
    have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    constructor
    · rw [lt_div_iff_of_neg (by linarith only [hs_neg])]; linarith only [hlo]
    · rw [div_le_iff_of_neg (by linarith only [hs_neg])]
      have hcrit : Real.sqrt 3 * s ≤ -1 := by
        have h := hle; unfold close2SCrit at h
        have hmul := mul_le_mul_of_nonneg_left h h3p.le
        rw [mul_div_cancel₀ (-1 : ℝ) h3p.ne'] at hmul
        exact hmul
      linarith only [hcrit]
  · push Not at hle
    rw [close2RhoLens_eq_top hle.le]
    set w := close2W0TopClamped s
    have hw := close2W0TopClamped_mem s
    have hw_sq : w ^ 2 ≤ 1 / 2 := by
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith only [hw.1, hw.2, hsq]
    have hg_hi : close2G0 w ≤ 1 / 2 := (close2G0_bounds w).2
    have hg_lo : -1 / 2 ≤ close2G0 w := by
      rw [← close2G0_sqrt_half]
      exact close2G0_antitoneOn hw.1 (Real.sqrt_nonneg _) hw.2
    have hsum : w ^ 2 + close2G0 w ^ 2 ≤ 3 / 4 := by nlinarith only [hw_sq, hg_lo, hg_hi]
    constructor
    · exact close2G0_rad_gt_quarter w
    · calc Real.sqrt (w ^ 2 + close2G0 w ^ 2)
          ≤ Real.sqrt (3 / 4) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt 3 / 2 := by
            rw [Real.sqrt_div (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

lemma close2RhoLens_lt_one {s : ℝ} (hlo : -1 ≤ s) (hhi : s ≤ 1) : close2RhoLens s < 1 := by
  have h := (close2RhoLens_bounds hlo hhi).2
  have h3 : Real.sqrt 3 < 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [hsq, Real.sqrt_nonneg 3]
  linarith only [h, h3]

lemma strictAntiOn_close2RhoLens : StrictAntiOn close2RhoLens (Set.Icc close2SCrit 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [close2RhoLens_eq_top hs₁.1, close2RhoLens_eq_top hs₂.1]
  have hs₁1 : s₁ ≤ 1 := by linarith only [hs₁.2]
  have hs₂1 : s₂ ≤ 1 := by linarith only [hs₂.2]
  set w₁ := close2W0TopClamped s₁
  set w₂ := close2W0TopClamped s₂
  have hw₁ := close2W0TopClamped_mem s₁
  have hw₂ := close2W0TopClamped_mem s₂
  have hw_lt : w₂ < w₁ := by
    have h := strictAnti_close2W0TopHomeo
      (a := ⟨s₁, hs₁.1, hs₁1⟩) (b := ⟨s₂, hs₂.1, hs₂1⟩) hlt
    have heq₁ : w₁ = (close2W0TopHomeo ⟨s₁, hs₁.1, hs₁1⟩).1 := by
      dsimp only [w₁]; unfold close2W0TopClamped
      congr 2; apply Subtype.ext; simp [min_eq_right hs₁1, max_eq_right hs₁.1]
    have heq₂ : w₂ = (close2W0TopHomeo ⟨s₂, hs₂.1, hs₂1⟩).1 := by
      dsimp only [w₂]; unfold close2W0TopClamped
      congr 2; apply Subtype.ext; simp [min_eq_right hs₂1, max_eq_right hs₂.1]
    rw [heq₁, heq₂]; exact h
  have hg₂_le : close2G0 w₂ ≤ 0 := by
    have hst := close2STop_close2W0TopClamped hs₂.1 hs₂1
    unfold close2STop at hst
    have hrp := close2G0_rad_pos w₂
    have := (div_le_iff₀ hrp).mp (hst.le.trans hs₂.2)
    linarith only [this]
  have hg_le : close2G0 w₁ ≤ close2G0 w₂ := close2G0_antitoneOn hw₂.1 hw₁.1 hw_lt.le
  have hsq_lt : w₂ ^ 2 + close2G0 w₂ ^ 2 < w₁ ^ 2 + close2G0 w₁ ^ 2 := by
    nlinarith only [hw₂.1, hw_lt, hg_le, hg₂_le]
  exact Real.sqrt_lt_sqrt (by positivity) hsq_lt

attribute [irreducible] close2W0TopClamped

end LensRadiusModel

/-! ## Section 3: Piecewise-Linear Radial Map `close2V1OfRS` and Inverse `close2ROfV1S` -/

section RadialMap

/-- Maps `r ∈ (15/136, 165/16)` monotonically onto `v₁ ∈ (-9/8, 9/8)` with
`[15/136, 1/8, close2RhoLens s, 10, 165/16] ↦ [-9/8, -1, 0, 1, 9/8]`. -/
def close2V1OfRS (r s : ℝ) : ℝ :=
  if r ≤ 1 / 8 then -1 + (17 / 2) * (r - 1 / 8)
  else if r ≤ close2RhoLens s then (r - close2RhoLens s) / (close2RhoLens s - 1 / 8)
  else if r ≤ 10 then (r - close2RhoLens s) / (10 - close2RhoLens s)
  else 1 + (2 / 5) * (r - 10)

/-- Closed-form radial inverse `v₁ ↦ r` for `s ∈ [-1, 1]`. -/
def close2ROfV1S (v₁ s : ℝ) : ℝ :=
  if v₁ ≤ -1 then 1 / 8 + (2 / 17) * (v₁ + 1)
  else if v₁ ≤ 0 then close2RhoLens s + v₁ * (close2RhoLens s - 1 / 8)
  else if v₁ ≤ 1 then close2RhoLens s + v₁ * (10 - close2RhoLens s)
  else 10 + (5 / 2) * (v₁ - 1)

lemma close2ROfV1S_close2V1OfRS {r s : ℝ} (hlo : -1 ≤ s) (hhi : s ≤ 1) :
    close2ROfV1S (close2V1OfRS r s) s = r := by
  have hρ_lo : 1 / 4 < close2RhoLens s := (close2RhoLens_bounds hlo hhi).1
  have hρ_hi : close2RhoLens s < 1 := close2RhoLens_lt_one hlo hhi
  have hd1 : 0 < close2RhoLens s - 1 / 8 := by linarith only [hρ_lo]
  have hd2 : 0 < 10 - close2RhoLens s := by linarith only [hρ_hi]
  unfold close2V1OfRS
  split_ifs with h1 h2 h3 <;> unfold close2ROfV1S
  · rw [if_pos (by linarith only [h1])]; ring
  · have hv_gt : -1 < (r - close2RhoLens s) / (close2RhoLens s - 1 / 8) := by
      rw [lt_div_iff₀ hd1]; linarith only [h1]
    have hv_le : (r - close2RhoLens s) / (close2RhoLens s - 1 / 8) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [h2]) hd1.le
    rw [if_neg (not_le.mpr hv_gt), if_pos hv_le, div_mul_cancel₀ _ hd1.ne']; ring
  · have hv_gt : 0 < (r - close2RhoLens s) / (10 - close2RhoLens s) :=
      div_pos (by linarith only [h2]) hd2
    have hv_le : (r - close2RhoLens s) / (10 - close2RhoLens s) ≤ 1 :=
      (div_le_one hd2).mpr (by linarith only [h3])
    rw [if_neg (by linarith only [hv_gt]), if_neg (not_le.mpr hv_gt), if_pos hv_le,
      div_mul_cancel₀ _ hd2.ne']; ring
  · have hv_gt : 1 < 1 + 2 / 5 * (r - 10) := by linarith only [h3]
    rw [if_neg (by linarith only [hv_gt]), if_neg (by linarith only [hv_gt]),
      if_neg (not_le.mpr hv_gt)]; ring

lemma close2V1OfRS_close2ROfV1S {v₁ s : ℝ} (hlo : -1 ≤ s) (hhi : s ≤ 1) :
    close2V1OfRS (close2ROfV1S v₁ s) s = v₁ := by
  have hρ_lo : 1 / 4 < close2RhoLens s := (close2RhoLens_bounds hlo hhi).1
  have hρ_hi : close2RhoLens s < 1 := close2RhoLens_lt_one hlo hhi
  have hd1 : 0 < close2RhoLens s - 1 / 8 := by linarith only [hρ_lo]
  have hd2 : 0 < 10 - close2RhoLens s := by linarith only [hρ_hi]
  unfold close2ROfV1S
  split_ifs with h1 h2 h3 <;> unfold close2V1OfRS
  · rw [if_pos (by linarith only [h1])]; ring
  · have hr_gt : 1 / 8 < close2RhoLens s + v₁ * (close2RhoLens s - 1 / 8) := by
      nlinarith only [h1, hd1]
    have hr_le : close2RhoLens s + v₁ * (close2RhoLens s - 1 / 8) ≤ close2RhoLens s := by
      nlinarith only [h2, hd1]
    rw [if_neg (not_le.mpr hr_gt), if_pos hr_le]
    rw [show close2RhoLens s + v₁ * (close2RhoLens s - 1 / 8) - close2RhoLens s =
        v₁ * (close2RhoLens s - 1 / 8) by ring, mul_div_cancel_right₀ _ hd1.ne']
  · have hr_gt : close2RhoLens s < close2RhoLens s + v₁ * (10 - close2RhoLens s) := by
      nlinarith only [h2, hd2]
    have hr_le : close2RhoLens s + v₁ * (10 - close2RhoLens s) ≤ 10 := by
      nlinarith only [h3, hd2]
    rw [if_neg (by linarith only [hr_gt, hρ_lo]), if_neg (not_le.mpr hr_gt), if_pos hr_le]
    rw [show close2RhoLens s + v₁ * (10 - close2RhoLens s) - close2RhoLens s =
        v₁ * (10 - close2RhoLens s) by ring, mul_div_cancel_right₀ _ hd2.ne']
  · have hr_gt : 10 < 10 + 5 / 2 * (v₁ - 1) := by linarith only [h3]
    rw [if_neg (by linarith only [hr_gt]), if_neg (by linarith only [hr_gt, hρ_hi]),
      if_neg (not_le.mpr hr_gt)]; ring

lemma close2V1OfRS_Ioo_iff {r s : ℝ} (hlo : -1 ≤ s) (hhi : s ≤ 1) :
    (15 / 136 < r ∧ r < 165 / 16) ↔ (-9 / 8 < close2V1OfRS r s ∧ close2V1OfRS r s < 9 / 8) := by
  have hρ_lo : 1 / 4 < close2RhoLens s := (close2RhoLens_bounds hlo hhi).1
  have hρ_hi : close2RhoLens s < 1 := close2RhoLens_lt_one hlo hhi
  have hd1 : 0 < close2RhoLens s - 1 / 8 := by linarith only [hρ_lo]
  have hd2 : 0 < 10 - close2RhoLens s := by linarith only [hρ_hi]
  unfold close2V1OfRS
  split_ifs with h1 h2 h3
  · constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2, h1]
  · have hv_gt : -1 < (r - close2RhoLens s) / (close2RhoLens s - 1 / 8) :=
      (lt_div_iff₀ hd1).mpr (by linarith only [h1])
    have hv_le : (r - close2RhoLens s) / (close2RhoLens s - 1 / 8) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [h2]) hd1.le
    exact iff_of_true ⟨by linarith only [h1], by linarith only [h2, hρ_hi]⟩
      ⟨by linarith only [hv_gt], by linarith only [hv_le]⟩
  · have hv_gt : 0 < (r - close2RhoLens s) / (10 - close2RhoLens s) :=
      div_pos (by linarith only [h2]) hd2
    have hv_le : (r - close2RhoLens s) / (10 - close2RhoLens s) ≤ 1 :=
      (div_le_one hd2).mpr (by linarith only [h3])
    exact iff_of_true ⟨by linarith only [h2, hρ_lo], by linarith only [h3]⟩
      ⟨by linarith only [hv_gt], by linarith only [hv_le]⟩
  · constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2, h3]

lemma close2V1OfRS_Icc_iff {r s : ℝ} (hlo : -1 ≤ s) (hhi : s ≤ 1) :
    (1 / 8 ≤ r ∧ r ≤ 10) ↔ (-1 ≤ close2V1OfRS r s ∧ close2V1OfRS r s ≤ 1) := by
  have hρ_lo : 1 / 4 < close2RhoLens s := (close2RhoLens_bounds hlo hhi).1
  have hρ_hi : close2RhoLens s < 1 := close2RhoLens_lt_one hlo hhi
  have hd1 : 0 < close2RhoLens s - 1 / 8 := by linarith only [hρ_lo]
  have hd2 : 0 < 10 - close2RhoLens s := by linarith only [hρ_hi]
  unfold close2V1OfRS
  split_ifs with h1 h2 h3
  · constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2, h1]
  · have hv_gt : -1 < (r - close2RhoLens s) / (close2RhoLens s - 1 / 8) :=
      (lt_div_iff₀ hd1).mpr (by linarith only [h1])
    have hv_le : (r - close2RhoLens s) / (close2RhoLens s - 1 / 8) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [h2]) hd1.le
    exact iff_of_true ⟨by linarith only [h1], by linarith only [h2, hρ_hi]⟩
      ⟨by linarith only [hv_gt], by linarith only [hv_le]⟩
  · have hv_gt : 0 < (r - close2RhoLens s) / (10 - close2RhoLens s) :=
      div_pos (by linarith only [h2]) hd2
    have hv_le : (r - close2RhoLens s) / (10 - close2RhoLens s) ≤ 1 :=
      (div_le_one hd2).mpr (by linarith only [h3])
    exact iff_of_true ⟨by linarith only [h2, hρ_lo], h3⟩
      ⟨by linarith only [hv_gt], hv_le⟩
  · constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2, h3]

lemma close2V1OfRS_eq_zero_iff {r s : ℝ} (hlo : -1 ≤ s) (hhi : s ≤ 1) :
    close2V1OfRS r s = 0 ↔ r = close2RhoLens s := by
  constructor
  · intro h
    have hinv := close2ROfV1S_close2V1OfRS (r := r) hlo hhi
    rw [h] at hinv
    have h0 : close2ROfV1S 0 s = close2RhoLens s := by
      unfold close2ROfV1S; simp
    rw [h0] at hinv; exact hinv.symm
  · rintro rfl
    have hρ_lo : 1 / 4 < close2RhoLens s := (close2RhoLens_bounds hlo hhi).1
    unfold close2V1OfRS
    rw [if_neg (by linarith only [hρ_lo]), if_pos le_rfl, sub_self, zero_div]

lemma close2V1OfRS_eq_outer {r s : ℝ} (hlo : -1 ≤ s) (hhi : s ≤ 1)
    (hr : close2RhoLens s ≤ r) :
    close2V1OfRS r s =
      if r ≤ 10 then (r - close2RhoLens s) / (10 - close2RhoLens s)
      else 1 + (2 / 5) * (r - 10) := by
  have hρ_lo : 1 / 4 < close2RhoLens s := (close2RhoLens_bounds hlo hhi).1
  have hρ_hi : close2RhoLens s < 1 := close2RhoLens_lt_one hlo hhi
  unfold close2V1OfRS
  rw [if_neg (by linarith only [hρ_lo, hr])]
  by_cases heq : r ≤ close2RhoLens s
  · have hEq : r = close2RhoLens s := le_antisymm heq hr
    rw [if_pos heq, if_pos (by linarith only [hEq, hρ_hi]), hEq, sub_self, zero_div, zero_div]
  · rw [if_neg heq]

lemma continuousOn_close2V1OfRS :
    ContinuousOn (fun p : ℝ × ℝ => close2V1OfRS p.1 p.2) (Set.univ ×ˢ Set.Icc (-1) 1) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc (-1) 1
  change ContinuousOn (fun p : ℝ × ℝ => close2V1OfRS p.1 p.2) S
  rw [continuousOn_iff_continuous_domRestrict]
  have hp1 : Continuous (fun q : S => q.1.1) := continuous_fst.comp continuous_subtype_val
  have hρ : Continuous (fun q : S => close2RhoLens q.1.2) :=
    continuousOn_close2RhoLens.comp_continuous (continuous_snd.comp continuous_subtype_val) (fun q => q.2.2)
  let C1 : Set S := {q | q.1.1 ≤ 1 / 8}
  let C2 : Set S := {q | 1 / 8 ≤ q.1.1 ∧ q.1.1 ≤ close2RhoLens q.1.2}
  let C3 : Set S := {q | close2RhoLens q.1.2 ≤ q.1.1 ∧ q.1.1 ≤ 10}
  let C4 : Set S := {q | 10 ≤ q.1.1}
  have hC1 : IsClosed C1 := isClosed_le hp1 continuous_const
  have hC2 : IsClosed C2 := (isClosed_le continuous_const hp1).inter (isClosed_le hp1 hρ)
  have hC3 : IsClosed C3 := (isClosed_le hρ hp1).inter (isClosed_le hp1 continuous_const)
  have hC4 : IsClosed C4 := isClosed_le continuous_const hp1
  have hEq : (Set.univ : Set S) = C1 ∪ (C2 ∪ (C3 ∪ C4)) := by
    ext q; simp only [C1, C2, C3, C4, mem_univ, mem_union, mem_ofPred_eq, true_iff]
    by_cases h1 : q.1.1 ≤ 1 / 8
    · exact Or.inl h1
    · by_cases h2 : q.1.1 ≤ close2RhoLens q.1.2
      · exact Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
      · by_cases h3 : q.1.1 ≤ 10
        · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_ge h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr (le_of_not_ge h3)))
  rw [← continuousOn_univ, hEq]
  refine ContinuousOn.union_of_isClosed ?_
    (ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hC3 hC4) hC2 (hC3.union hC4))
    hC1 (hC2.union (hC3.union hC4))
  · refine ((continuous_const (y := (-1 : ℝ))).add
        ((continuous_const (y := (17 / 2 : ℝ))).mul (hp1.sub (continuous_const (y := (1 / 8 : ℝ)))))).continuousOn.congr fun q hq => by
      have hq' : q.1.1 ≤ 1 / 8 := hq
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      change close2V1OfRS q.1.1 q.1.2 = _; unfold close2V1OfRS; rw [if_pos hq']
  · refine ((hp1.sub hρ).continuousOn.div (hρ.sub (continuous_const (y := (1 / 8 : ℝ)))).continuousOn fun q _ => by
        change close2RhoLens q.1.2 - 1 / 8 ≠ 0
        linarith only [(close2RhoLens_bounds q.2.2.1 q.2.2.2).1]).congr fun q hq => by
      have hρ_lo := (close2RhoLens_bounds q.2.2.1 q.2.2.2).1
      have hq1 : 1 / 8 ≤ q.1.1 := hq.1
      have hq2 : q.1.1 ≤ close2RhoLens q.1.2 := hq.2
      dsimp only [Pi.sub_apply, Pi.div_apply]
      change close2V1OfRS q.1.1 q.1.2 = _; unfold close2V1OfRS
      by_cases h1 : q.1.1 ≤ 1 / 8
      · have heq : q.1.1 = 1 / 8 := le_antisymm h1 hq1
        rw [if_pos h1, heq]
        have hd : close2RhoLens q.1.2 - 1 / 8 ≠ 0 := by linarith only [hρ_lo]
        rw [show (1 / 8 : ℝ) - close2RhoLens q.1.2 = -(close2RhoLens q.1.2 - 1 / 8) by ring,
          neg_div, div_self hd]; ring
      · rw [if_neg h1, if_pos hq2]
  · refine ((hp1.sub hρ).continuousOn.div ((continuous_const (y := (10 : ℝ))).sub hρ).continuousOn fun q _ => by
        change 10 - close2RhoLens q.1.2 ≠ 0
        linarith only [close2RhoLens_lt_one q.2.2.1 q.2.2.2]).congr fun q hq => by
      have hq1 : close2RhoLens q.1.2 ≤ q.1.1 := hq.1
      have hq2 : q.1.1 ≤ 10 := hq.2
      dsimp only [Pi.sub_apply, Pi.div_apply]
      change close2V1OfRS q.1.1 q.1.2 = _
      rw [close2V1OfRS_eq_outer q.2.2.1 q.2.2.2 hq1, if_pos hq2]
  · refine ((continuous_const (y := (1 : ℝ))).add
        ((continuous_const (y := (2 / 5 : ℝ))).mul (hp1.sub (continuous_const (y := (10 : ℝ)))))).continuousOn.congr fun q hq => by
      have hq' : 10 ≤ q.1.1 := hq
      have hρ_hi := close2RhoLens_lt_one q.2.2.1 q.2.2.2
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      change close2V1OfRS q.1.1 q.1.2 = _
      rw [close2V1OfRS_eq_outer q.2.2.1 q.2.2.2 (by linarith only [hq', hρ_hi])]
      by_cases h3 : q.1.1 ≤ 10
      · have heq : q.1.1 = 10 := le_antisymm h3 hq'
        rw [if_pos h3, heq, div_self (by linarith only [hρ_hi])]; ring
      · rw [if_neg h3]

lemma continuousOn_close2ROfV1S :
    ContinuousOn (fun p : ℝ × ℝ => close2ROfV1S p.1 p.2) (Set.univ ×ˢ Set.Icc (-1) 1) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc (-1) 1
  change ContinuousOn (fun p : ℝ × ℝ => close2ROfV1S p.1 p.2) S
  rw [continuousOn_iff_continuous_domRestrict]
  have hp1 : Continuous (fun q : S => q.1.1) := continuous_fst.comp continuous_subtype_val
  have hρ : Continuous (fun q : S => close2RhoLens q.1.2) :=
    continuousOn_close2RhoLens.comp_continuous (continuous_snd.comp continuous_subtype_val) (fun q => q.2.2)
  let C1 : Set S := {q | q.1.1 ≤ -1}
  let C2 : Set S := {q | -1 ≤ q.1.1 ∧ q.1.1 ≤ 0}
  let C3 : Set S := {q | 0 ≤ q.1.1 ∧ q.1.1 ≤ 1}
  let C4 : Set S := {q | 1 ≤ q.1.1}
  have hC1 : IsClosed C1 := isClosed_le hp1 continuous_const
  have hC2 : IsClosed C2 := (isClosed_le continuous_const hp1).inter (isClosed_le hp1 continuous_const)
  have hC3 : IsClosed C3 := (isClosed_le continuous_const hp1).inter (isClosed_le hp1 continuous_const)
  have hC4 : IsClosed C4 := isClosed_le continuous_const hp1
  have hEq : (Set.univ : Set S) = C1 ∪ (C2 ∪ (C3 ∪ C4)) := by
    ext q; simp only [C1, C2, C3, C4, mem_univ, mem_union, mem_ofPred_eq, true_iff]
    by_cases h1 : q.1.1 ≤ -1
    · exact Or.inl h1
    · by_cases h2 : q.1.1 ≤ 0
      · exact Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
      · by_cases h3 : q.1.1 ≤ 1
        · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_ge h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr (le_of_not_ge h3)))
  rw [← continuousOn_univ, hEq]
  refine ContinuousOn.union_of_isClosed ?_
    (ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hC3 hC4) hC2 (hC3.union hC4))
    hC1 (hC2.union (hC3.union hC4))
  · refine ((continuous_const (y := (1 / 8 : ℝ))).add
        ((continuous_const (y := (2 / 17 : ℝ))).mul (hp1.add (continuous_const (y := (1 : ℝ)))))).continuousOn.congr fun q hq => by
      have hq' : q.1.1 ≤ -1 := hq
      dsimp only [Pi.add_apply, Pi.mul_apply]
      change close2ROfV1S q.1.1 q.1.2 = _; unfold close2ROfV1S; rw [if_pos hq']
  · refine (hρ.add (hp1.mul (hρ.sub (continuous_const (y := (1 / 8 : ℝ)))))).continuousOn.congr fun q hq => by
      have hq1 : -1 ≤ q.1.1 := hq.1
      have hq2 : q.1.1 ≤ 0 := hq.2
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      change close2ROfV1S q.1.1 q.1.2 = _; unfold close2ROfV1S
      by_cases h1 : q.1.1 ≤ -1
      · have heq : q.1.1 = -1 := le_antisymm h1 hq1
        rw [if_pos h1, heq]; ring
      · rw [if_neg h1, if_pos hq2]
  · refine (hρ.add (hp1.mul ((continuous_const (y := (10 : ℝ))).sub hρ))).continuousOn.congr fun q hq => by
      have hq1 : 0 ≤ q.1.1 := hq.1
      have hq2 : q.1.1 ≤ 1 := hq.2
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      change close2ROfV1S q.1.1 q.1.2 = _; unfold close2ROfV1S
      rw [if_neg (by linarith only [hq1])]
      by_cases h2 : q.1.1 ≤ 0
      · have heq : q.1.1 = 0 := le_antisymm h2 hq1
        rw [if_pos h2, heq]; ring
      · rw [if_neg h2, if_pos hq2]
  · refine ((continuous_const (y := (10 : ℝ))).add
        ((continuous_const (y := (5 / 2 : ℝ))).mul (hp1.sub (continuous_const (y := (1 : ℝ)))))).continuousOn.congr fun q hq => by
      have hq' : 1 ≤ q.1.1 := hq
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      change close2ROfV1S q.1.1 q.1.2 = _; unfold close2ROfV1S
      rw [if_neg (by linarith only [hq']), if_neg (by linarith only [hq'])]
      by_cases h3 : q.1.1 ≤ 1
      · have heq : q.1.1 = 1 := le_antisymm h3 hq'
        rw [if_pos h3, heq]; ring
      · rw [if_neg h3]

end RadialMap

/-! ## Section 4: Outer Sheet Legs `s_F(v₁)` and `s_G(v₁)` and Separation `s_G < s_F` -/

section OuterLegs

def close2W0FMax : ℝ := Real.sqrt ((165 / 16 : ℝ) ^ 2 - 1 / 4)
def close2W0GMax : ℝ := Real.sqrt ((165 / 16 : ℝ) ^ 2 - 9 / 4)

lemma close2W0FMax_gt : Real.sqrt (1 / 2) < close2W0FMax := by
  unfold close2W0FMax
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma close2W0GMax_gt_one : 1 < close2W0GMax := by
  unfold close2W0GMax
  have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
  rw [this]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma close2W0GMax_gt : Real.sqrt (1 / 2) < close2W0GMax := by
  have h : Real.sqrt (1 / 2) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact lt_trans h close2W0GMax_gt_one

def close2LegFR (w₀ : ℝ) : ℝ := Real.sqrt (w₀ ^ 2 + 1 / 4)
def close2LegFS (w₀ : ℝ) : ℝ := -1 / (2 * close2LegFR w₀)
def close2LegFV1 (w₀ : ℝ) : ℝ := close2V1OfRS (close2LegFR w₀) (close2LegFS w₀)

def close2LegGR (w₀ : ℝ) : ℝ := Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2)
def close2LegGS (w₀ : ℝ) : ℝ := close2G0 w₀ / close2LegGR w₀
def close2LegGV1 (w₀ : ℝ) : ℝ := close2V1OfRS (close2LegGR w₀) (close2LegGS w₀)

lemma close2LegFR_pos (w₀ : ℝ) : 0 < close2LegFR w₀ :=
  Real.sqrt_pos.mpr (by nlinarith only [sq_nonneg w₀])

lemma close2LegFR_sqrt_half : close2LegFR (Real.sqrt (1 / 2)) = Real.sqrt 3 / 2 := by
  unfold close2LegFR
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by ring,
    Real.sqrt_div (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

lemma close2LegFR_max : close2LegFR close2W0FMax = 165 / 16 := by
  unfold close2LegFR close2W0FMax
  rw [Real.sq_sqrt (by norm_num), show (165 / 16 : ℝ) ^ 2 - 1 / 4 + 1 / 4 = (165 / 16) ^ 2 by ring,
    Real.sqrt_sq (by norm_num)]

lemma close2LegFS_bounds {w₀ : ℝ} (hw : Real.sqrt (1 / 2) ≤ w₀) :
    close2SCrit ≤ close2LegFS w₀ ∧ close2LegFS w₀ < 0 := by
  have hr_ge : Real.sqrt 3 / 2 ≤ close2LegFR w₀ := by
    rw [← close2LegFR_sqrt_half]
    unfold close2LegFR
    exact Real.sqrt_le_sqrt (by nlinarith only [hw, Real.sqrt_nonneg (1 / 2)])
  have hr_pos : 0 < close2LegFR w₀ := close2LegFR_pos w₀
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  unfold close2LegFS close2SCrit
  constructor
  · rw [div_le_div_iff₀ h3p (by linarith only [hr_pos])]; nlinarith only [hr_ge]
  · exact div_neg_of_neg_of_pos (by norm_num) (by linarith only [hr_pos])

lemma close2LegFV1_start : close2LegFV1 (Real.sqrt (1 / 2)) = 0 := by
  unfold close2LegFV1
  have hs : close2LegFS (Real.sqrt (1 / 2)) = close2SCrit := by
    unfold close2LegFS close2SCrit; rw [close2LegFR_sqrt_half]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  rw [hs, close2V1OfRS_eq_zero_iff (by linarith only [close2SCrit_bounds.1])
    (by linarith only [close2SCrit_bounds.2]), close2LegFR_sqrt_half]
  unfold close2RhoLens; rw [if_pos le_rfl]; unfold close2SCrit
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']

lemma close2LegFV1_end : close2LegFV1 close2W0FMax = 9 / 8 := by
  unfold close2LegFV1
  have hs := close2LegFS_bounds close2W0FMax_gt.le
  have hρ1 := close2RhoLens_lt_one (s := close2LegFS close2W0FMax)
    (by linarith only [hs.1, close2SCrit_bounds.1]) (by linarith only [hs.2])
  rw [close2V1OfRS_eq_outer (by linarith only [hs.1, close2SCrit_bounds.1]) (by linarith only [hs.2])
    (by rw [close2LegFR_max]; linarith only [hρ1])]
  rw [close2LegFR_max, if_neg (by norm_num)]; norm_num

lemma strictMonoOn_close2LegFV1 : StrictMonoOn close2LegFV1 (Set.Ici (Real.sqrt (1 / 2))) := by
  intro a ha b hb hlt
  have ha' : Real.sqrt (1 / 2) ≤ a := ha
  have hb' : Real.sqrt (1 / 2) ≤ b := hb
  have ha0 : 0 ≤ a := le_trans (Real.sqrt_nonneg _) ha'
  have hr_lt : close2LegFR a < close2LegFR b := by
    unfold close2LegFR
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith only [ha0, hlt])
  have hra_ge : Real.sqrt 3 / 2 ≤ close2LegFR a := by
    rw [← close2LegFR_sqrt_half]; unfold close2LegFR
    exact Real.sqrt_le_sqrt (by nlinarith only [ha', Real.sqrt_nonneg (1 / 2)])
  have hra_pos : 0 < close2LegFR a := close2LegFR_pos a
  have hrb_pos : 0 < close2LegFR b := close2LegFR_pos b
  have hsa := close2LegFS_bounds ha'
  have hsb := close2LegFS_bounds hb'
  have hs_lt : close2LegFS a < close2LegFS b := by
    unfold close2LegFS
    rw [div_lt_div_iff₀ (by linarith only [hra_pos]) (by linarith only [hrb_pos])]
    linarith only [hr_lt]
  have hρ_gt : close2RhoLens (close2LegFS b) < close2RhoLens (close2LegFS a) :=
    strictAntiOn_close2RhoLens ⟨hsa.1, hsa.2.le⟩ ⟨hsb.1, hsb.2.le⟩ hs_lt
  have hρa_le : close2RhoLens (close2LegFS a) ≤ close2LegFR a :=
    (close2RhoLens_bounds (by linarith only [hsa.1, close2SCrit_bounds.1]) (by linarith only [hsa.2])).2.trans hra_ge
  have hρb_le : close2RhoLens (close2LegFS b) ≤ close2LegFR b :=
    (close2RhoLens_bounds (by linarith only [hsb.1, close2SCrit_bounds.1]) (by linarith only [hsb.2])).2.trans (hra_ge.trans hr_lt.le)
  have hρa_lt1 := close2RhoLens_lt_one (s := close2LegFS a)
    (by linarith only [hsa.1, close2SCrit_bounds.1]) (by linarith only [hsa.2])
  have hρb_lt1 := close2RhoLens_lt_one (s := close2LegFS b)
    (by linarith only [hsb.1, close2SCrit_bounds.1]) (by linarith only [hsb.2])
  unfold close2LegFV1
  rw [close2V1OfRS_eq_outer (by linarith only [hsa.1, close2SCrit_bounds.1]) (by linarith only [hsa.2]) hρa_le,
    close2V1OfRS_eq_outer (by linarith only [hsb.1, close2SCrit_bounds.1]) (by linarith only [hsb.2]) hρb_le]
  split_ifs with ha10 hb10 hb10
  · rw [div_lt_div_iff₀ (by linarith only [hρa_lt1]) (by linarith only [hρb_lt1])]
    nlinarith only [hr_lt, hρ_gt, ha10, hb10, hρa_lt1, hρb_lt1]
  · have h1 : (close2LegFR a - close2RhoLens (close2LegFS a)) / (10 - close2RhoLens (close2LegFS a)) ≤ 1 :=
      (div_le_one (by linarith only [hρa_lt1])).mpr (by linarith only [ha10])
    linarith only [h1, hb10]
  · linarith only [hr_lt, ha10, hb10]
  · linarith only [hr_lt]

private lemma close2LegGR_strictMono : StrictMonoOn close2LegGR (Set.Ici (Real.sqrt (1 / 2))) := by
  intro a ha b hb hlt
  have ha' : Real.sqrt (1 / 2) ≤ a := ha
  have ha0 : 0 ≤ a := le_trans (Real.sqrt_nonneg _) ha'
  have hga : close2G0 a ≤ -1 / 2 :=
    close2G0_sqrt_half ▸ close2G0_antitoneOn (mem_Ici.mpr (Real.sqrt_nonneg _)) (mem_Ici.mpr ha0) ha'
  have hgab : close2G0 b ≤ close2G0 a :=
    close2G0_antitoneOn (mem_Ici.mpr ha0) (mem_Ici.mpr (by linarith only [ha0, hlt])) hlt.le
  unfold close2LegGR
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith only [ha0, hlt, hga, hgab])

lemma close2LegGS_bounds {w₀ : ℝ} (hw : Real.sqrt (1 / 2) ≤ w₀) :
    -1 < close2LegGS w₀ ∧ close2LegGS w₀ < 0 := by
  have hw0 : 0 < w₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hw
  have hg : close2G0 w₀ ≤ -1 / 2 :=
    close2G0_sqrt_half ▸ close2G0_antitoneOn (Real.sqrt_nonneg _) hw0.le hw
  have hr : 0 < close2LegGR w₀ := close2G0_rad_pos w₀
  have hlt : |close2G0 w₀| < close2LegGR w₀ := by
    have hsq : close2LegGR w₀ ^ 2 = w₀ ^ 2 + close2G0 w₀ ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [abs_of_neg (by linarith only [hg])]
    nlinarith only [hsq, hw0, hr, hg]
  unfold close2LegGS
  constructor
  · rw [lt_div_iff₀ hr, abs_of_neg (by linarith only [hg])] at *; linarith only [hlt]
  · exact div_neg_of_neg_of_pos (by linarith only [hg]) hr

/-- On `[√(1/2), 3/√2]`, `close2LegGS w₀ ≤ close2SCrit`! -/
private lemma close2LegGS_le_crit {w₀ : ℝ} (hlo : Real.sqrt (1 / 2) ≤ w₀) (hhi : w₀ ≤ 3 / Real.sqrt 2) :
    close2LegGS w₀ ≤ close2SCrit := by
  have hw0 : 0 < w₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hlo
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hg_neg : close2G0 w₀ ≤ -1 / 2 :=
    close2G0_sqrt_half ▸ close2G0_antitoneOn (Real.sqrt_nonneg _) hw0.le hlo
  -- Suffices `w₀ ^ 2 ≤ 2 * close2G0 w₀ ^ 2`:
  have hkey : w₀ ^ 2 ≤ 2 * close2G0 w₀ ^ 2 := by
    by_cases h1 : 1 ≤ w₀
    · rw [close2G0_eq_neg_three_halves (by nlinarith only [h1])]
      have hsq : w₀ ^ 2 ≤ 9 / 2 := by
        have h := mul_le_mul_of_nonneg_left hhi h2p.le
        rw [mul_div_cancel₀ (3 : ℝ) h2p.ne'] at h
        have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hnn : 0 ≤ Real.sqrt 2 * w₀ := mul_nonneg h2p.le hw0.le
        have hsq' : (Real.sqrt 2 * w₀) ^ 2 ≤ 9 := by nlinarith only [h, hnn]
        rw [mul_pow, h2sq] at hsq'
        linarith only [hsq']
      linarith only [hsq]
    · push Not at h1
      set u := 1 - w₀ ^ 2
      have hw_sq_lo : 1 / 2 ≤ w₀ ^ 2 := by
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
        nlinarith only [hlo, Real.sqrt_nonneg (1 / 2), this]
      have hu0 : 0 ≤ u := by dsimp only [u]; nlinarith only [h1, hw0]
      have hu1 : u ≤ 1 / 2 := by dsimp only [u]; linarith only [hw_sq_lo]
      have hst := smoothTransition_le_linear_half hu0 hu1
      have hneg_g : 3 / 4 - u / 2 ≤ -close2G0 w₀ := by
        unfold close2G0; dsimp only [u] at hst ⊢; linarith only [hst]
      have hlin : w₀ ^ 2 / 2 ≤ (3 / 4 - u / 2) ^ 2 := by
        dsimp only [u]; nlinarith only [sq_nonneg (1 - 2 * (1 - w₀ ^ 2))]
      nlinarith only [hneg_g, hlin, hu1]
  have hr_pos : 0 < close2LegGR w₀ := close2G0_rad_pos w₀
  have hr_sq : close2LegGR w₀ ^ 2 = w₀ ^ 2 + close2G0 w₀ ^ 2 := Real.sq_sqrt (by positivity)
  have h3g : close2LegGR w₀ ≤ Real.sqrt 3 * (-close2G0 w₀) := by
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq_le : close2LegGR w₀ ^ 2 ≤ (Real.sqrt 3 * (-close2G0 w₀)) ^ 2 := by
      rw [mul_pow, h3sq, neg_sq]; linarith only [hr_sq, hkey]
    have hnn : 0 ≤ Real.sqrt 3 * (-close2G0 w₀) := mul_nonneg h3p.le (by linarith only [hg_neg])
    nlinarith only [hsq_le, hr_pos, hnn]
  unfold close2LegGS close2SCrit
  rw [div_le_div_iff₀ hr_pos h3p]
  linarith only [h3g]

/-- For `w₀ ≥ 3 / √2`, `close2LegGS w₀ ≥ close2SCrit` (with strict inequality for `w₀ > 3 / √2`). -/
private lemma close2LegGS_gt_crit_iff {w₀ : ℝ} (hw : Real.sqrt (1 / 2) ≤ w₀) :
    close2SCrit < close2LegGS w₀ ↔ 3 / Real.sqrt 2 < w₀ := by
  constructor
  · intro hgt
    by_contra hle; push Not at hle
    exact not_lt_of_ge (close2LegGS_le_crit hw hle) hgt
  · intro hgt
    have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hw_sq : 9 / 2 < w₀ ^ 2 := by
      have h := mul_lt_mul_of_pos_left hgt h2p
      rw [mul_div_cancel₀ (3 : ℝ) h2p.ne'] at h
      have hsq' : 9 < (Real.sqrt 2 * w₀) ^ 2 := by nlinarith only [h]
      rw [mul_pow, h2sq] at hsq'
      linarith only [hsq']
    have hg : close2G0 w₀ = -3 / 2 := close2G0_eq_neg_three_halves (by linarith only [hw_sq])
    have hr_pos : 0 < close2LegGR w₀ := close2G0_rad_pos w₀
    have hr_sq : close2LegGR w₀ ^ 2 = w₀ ^ 2 + 9 / 4 := by
      unfold close2LegGR; rw [hg, Real.sq_sqrt (by positivity)]; ring
    have h3g : Real.sqrt 3 * (3 / 2) < close2LegGR w₀ := by
      have hsq_lt : (Real.sqrt 3 * (3 / 2)) ^ 2 < close2LegGR w₀ ^ 2 := by
        rw [mul_pow, h3sq]; linarith only [hr_sq, hw_sq]
      nlinarith only [hsq_lt, hr_pos, h3p]
    unfold close2LegGS close2SCrit
    rw [hg, div_lt_div_iff₀ h3p hr_pos]
    linarith only [h3g]

lemma close2LegGR_ge_rho {w₀ : ℝ} (hw : Real.sqrt (1 / 2) ≤ w₀) :
    close2RhoLens (close2LegGS w₀) ≤ close2LegGR w₀ := by
  have hs := close2LegGS_bounds hw
  by_cases hle : close2LegGS w₀ ≤ close2SCrit
  · unfold close2RhoLens; rw [if_pos hle]; unfold close2LegGS
    have hg : close2G0 w₀ ≤ -1 / 2 :=
      close2G0_sqrt_half ▸ close2G0_antitoneOn (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) hw) hw
    have hr : 0 < close2LegGR w₀ := close2G0_rad_pos w₀
    have hEq : -1 / (2 * (close2G0 w₀ / close2LegGR w₀)) = close2LegGR w₀ / (-2 * close2G0 w₀) := by
      field_simp [hr.ne', (by linarith only [hg] : close2G0 w₀ ≠ 0)]
    rw [hEq, div_le_iff₀ (by linarith only [hg])]
    nlinarith only [hr, hg]
  · have hρ := (close2RhoLens_bounds hs.1.le (by linarith only [hs.2])).2
    have hr_ge : Real.sqrt 3 / 2 ≤ close2LegGR w₀ := by
      have hstart : close2LegGR (Real.sqrt (1 / 2)) = Real.sqrt 3 / 2 := by
        unfold close2LegGR
        rw [close2G0_sqrt_half, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2),
          show (1 / 2 : ℝ) + (-1 / 2 : ℝ) ^ 2 = 3 / 4 by ring, Real.sqrt_div (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [← hstart]
      exact close2LegGR_strictMono.monotoneOn (mem_Ici.mpr le_rfl) hw hw
    exact hρ.trans hr_ge

lemma close2LegGV1_start : close2LegGV1 (Real.sqrt (1 / 2)) = 0 := by
  unfold close2LegGV1
  have hs : close2LegGS (Real.sqrt (1 / 2)) = close2SCrit := close2STop_sqrt_half
  have hr : close2LegGR (Real.sqrt (1 / 2)) = Real.sqrt 3 / 2 := by
    unfold close2LegGR
    rw [close2G0_sqrt_half, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) + (-1 / 2 : ℝ) ^ 2 = 3 / 4 by ring, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hs, close2V1OfRS_eq_zero_iff (by linarith only [close2SCrit_bounds.1])
    (by linarith only [close2SCrit_bounds.2]), hr]
  unfold close2RhoLens; rw [if_pos le_rfl]; unfold close2SCrit
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']

lemma close2LegGR_max : close2LegGR close2W0GMax = 165 / 16 := by
  unfold close2LegGR
  have hg : close2G0 close2W0GMax = -3 / 2 :=
    close2G0_eq_neg_three_halves (by nlinarith only [close2W0GMax_gt_one])
  rw [hg]; unfold close2W0GMax
  rw [Real.sq_sqrt (by norm_num), show (165 / 16 : ℝ) ^ 2 - 9 / 4 + (-3 / 2) ^ 2 = (165 / 16) ^ 2 by ring,
    Real.sqrt_sq (by norm_num)]

lemma close2LegGV1_end : close2LegGV1 close2W0GMax = 9 / 8 := by
  unfold close2LegGV1
  have hs := close2LegGS_bounds close2W0GMax_gt.le
  rw [close2V1OfRS_eq_outer hs.1.le (by linarith only [hs.2]) (close2LegGR_ge_rho close2W0GMax_gt.le),
    close2LegGR_max, if_neg (by norm_num)]
  norm_num

private lemma smoothTransition_lt_half_of_lt {u : ℝ} (hu : u < 1 / 2) :
    Real.smoothTransition u < 1 / 2 := by
  by_cases h0 : u ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos h0]; norm_num
  · push Not at h0
    have h1 : u < 1 := by linarith only [hu]
    rw [smoothTransition_eq_exp_div h0 h1]
    set a := Real.exp (-u⁻¹)
    set b := Real.exp (-(1 - u)⁻¹)
    have ha : 0 < a := Real.exp_pos _
    have hb : 0 < b := Real.exp_pos _
    have hlt : a < b := by
      dsimp only [a, b]
      apply Real.exp_lt_exp.mpr
      have hinv : (1 - u)⁻¹ < u⁻¹ :=
        (inv_lt_inv₀ (by linarith only [h1]) h0).mpr (by linarith only [hu])
      linarith only [hinv]
    rw [div_lt_iff₀ (by linarith only [ha, hb])]
    linarith only [hlt]

/-- Strict monotonicity of `close2LegGV1` on `[√(1/2), ∞)`. -/
theorem strictMonoOn_close2LegGV1 : StrictMonoOn close2LegGV1 (Set.Ici (Real.sqrt (1 / 2))) := by
  have hstep1 : StrictMonoOn close2LegGV1 (Set.Icc (Real.sqrt (1 / 2)) (3 / Real.sqrt 2)) := by
    intro a ha b hb hlt
    have hsa := close2LegGS_bounds ha.1
    have hsb := close2LegGS_bounds hb.1
    have hca : close2LegGS a ≤ close2SCrit := close2LegGS_le_crit ha.1 ha.2
    have hcb : close2LegGS b ≤ close2SCrit := close2LegGS_le_crit hb.1 hb.2
    have hra_pos : 0 < close2LegGR a := close2G0_rad_pos a
    have hrb_pos : 0 < close2LegGR b := close2G0_rad_pos b
    have hr_lt : close2LegGR a < close2LegGR b := close2LegGR_strictMono ha.1 hb.1 hlt
    have hrb_le10 : close2LegGR b ≤ 10 := by
      have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hb_sq : b ^ 2 ≤ 9 / 2 := by
        have h := mul_le_mul_of_nonneg_left hb.2 h2p.le
        rw [mul_div_cancel₀ (3 : ℝ) h2p.ne'] at h
        have hsq' : (Real.sqrt 2 * b) ^ 2 ≤ 9 := by
          have hb0 : 0 ≤ b := le_trans (Real.sqrt_nonneg _) hb.1
          have hnn : 0 ≤ Real.sqrt 2 * b := mul_nonneg h2p.le hb0
          nlinarith only [h, hnn]
        rw [mul_pow, h2sq] at hsq'
        linarith only [hsq']
      have hg_sq : close2G0 b ^ 2 ≤ 9 / 4 := by
        have := close2G0_bounds b; nlinarith only [this.1, this.2]
      have hsq : close2LegGR b ^ 2 = b ^ 2 + close2G0 b ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith only [hsq, hb_sq, hg_sq, hrb_pos]
    have hra_le10 : close2LegGR a ≤ 10 := le_trans hr_lt.le hrb_le10
    set ka : ℝ := -2 * close2G0 a
    set kb : ℝ := -2 * close2G0 b
    have hka_ge : 1 ≤ ka := by
      have hg : close2G0 a ≤ -1 / 2 :=
        close2G0_sqrt_half ▸ close2G0_antitoneOn (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) ha.1) ha.1
      dsimp only [ka]; linarith only [hg]
    have hkab : ka ≤ kb := by
      have := close2G0_antitoneOn (le_trans (Real.sqrt_nonneg _) ha.1) (le_trans (Real.sqrt_nonneg _) hb.1) hlt.le
      dsimp only [ka, kb]; linarith only [this]
    have hkb_gt : 1 < kb := by
      have hb_gt : Real.sqrt (1 / 2) < b := lt_of_le_of_lt ha.1 hlt
      have hb_sq : 1 / 2 < b ^ 2 := by
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
        nlinarith only [hb_gt, Real.sqrt_nonneg (1 / 2), this]
      have hst := smoothTransition_lt_half_of_lt (u := 1 - b ^ 2) (by linarith only [hb_sq])
      dsimp only [kb]; unfold close2G0; linarith only [hst]
    have hρa_eq : close2RhoLens (close2LegGS a) = close2LegGR a / ka := by
      unfold close2RhoLens; rw [if_pos hca]; unfold close2LegGS; dsimp only [ka]
      field_simp [hra_pos.ne', (by linarith only [hka_ge] : close2G0 a ≠ 0)]
    have hρb_eq : close2RhoLens (close2LegGS b) = close2LegGR b / kb := by
      unfold close2RhoLens; rw [if_pos hcb]; unfold close2LegGS; dsimp only [kb]
      field_simp [hrb_pos.ne', (by linarith only [hkb_gt] : close2G0 b ≠ 0)]
    unfold close2LegGV1
    rw [close2V1OfRS_eq_outer hsa.1.le (by linarith only [hsa.2]) (close2LegGR_ge_rho ha.1),
      close2V1OfRS_eq_outer hsb.1.le (by linarith only [hsb.2]) (close2LegGR_ge_rho hb.1),
      if_pos hra_le10, if_pos hrb_le10, hρa_eq, hρb_eq]
    have hda : 0 < 10 - close2LegGR a / ka := by
      have : close2LegGR a / ka < 1 := hρa_eq ▸ close2RhoLens_lt_one hsa.1.le (by linarith only [hsa.2])
      linarith only [this]
    have hdb : 0 < 10 - close2LegGR b / kb := by
      have : close2LegGR b / kb < 1 := hρb_eq ▸ close2RhoLens_lt_one hsb.1.le (by linarith only [hsb.2])
      linarith only [this]
    rcases eq_or_lt_of_le hka_ge with hka1 | hka_gt
    · rw [← hka1, div_one, sub_self, zero_div]
      refine div_pos ?_ hdb
      have : close2LegGR b / kb < close2LegGR b := (div_lt_iff₀ (by linarith only [hkb_gt])).mpr (by nlinarith only [hrb_pos, hkb_gt])
      linarith only [this]
    · have hva_pos : 0 < (close2LegGR a - close2LegGR a / ka) / (10 - close2LegGR a / ka) := by
        refine div_pos ?_ hda
        have : close2LegGR a / ka < close2LegGR a := (div_lt_iff₀ (by linarith only [hka_gt])).mpr (by nlinarith only [hra_pos, hka_gt])
        linarith only [this]
      have hvb_pos : 0 < (close2LegGR b - close2LegGR b / kb) / (10 - close2LegGR b / kb) := by
        refine div_pos ?_ hdb
        have : close2LegGR b / kb < close2LegGR b := (div_lt_iff₀ (by linarith only [hkb_gt])).mpr (by nlinarith only [hrb_pos, hkb_gt])
        linarith only [this]
      -- Compare reciprocals: `1 / v = (10 / r - 1) / (k - 1) + 10 / r`!
      have hinv_a : ((close2LegGR a - close2LegGR a / ka) / (10 - close2LegGR a / ka))⁻¹ =
          (10 / close2LegGR a - 1) / (ka - 1) + 10 / close2LegGR a := by
        field_simp [hra_pos.ne', (by linarith only [hka_gt] : ka ≠ 0),
          (by linarith only [hka_gt] : ka - 1 ≠ 0), hda.ne']; ring
      have hinv_b : ((close2LegGR b - close2LegGR b / kb) / (10 - close2LegGR b / kb))⁻¹ =
          (10 / close2LegGR b - 1) / (kb - 1) + 10 / close2LegGR b := by
        field_simp [hrb_pos.ne', (by linarith only [hkb_gt] : kb ≠ 0),
          (by linarith only [hkb_gt] : kb - 1 ≠ 0), hdb.ne']; ring
      have h10_lt : 10 / close2LegGR b < 10 / close2LegGR a :=
        div_lt_div_of_pos_left (by norm_num) hra_pos hr_lt
      have hnum_nn : 0 ≤ 10 / close2LegGR b - 1 := by
        rw [sub_nonneg, le_div_iff₀ hrb_pos]; linarith only [hrb_le10]
      have hterm1 : (10 / close2LegGR b - 1) / (kb - 1) ≤ (10 / close2LegGR a - 1) / (ka - 1) := by
        calc (10 / close2LegGR b - 1) / (kb - 1)
            ≤ (10 / close2LegGR b - 1) / (ka - 1) :=
              div_le_div_of_nonneg_left hnum_nn (by linarith only [hka_gt]) (by linarith only [hkab])
          _ ≤ (10 / close2LegGR a - 1) / (ka - 1) :=
              div_le_div_of_nonneg_right (by linarith only [h10_lt]) (by linarith only [hka_gt])
      have hinv_lt : ((close2LegGR b - close2LegGR b / kb) / (10 - close2LegGR b / kb))⁻¹ <
          ((close2LegGR a - close2LegGR a / ka) / (10 - close2LegGR a / ka))⁻¹ := by
        rw [hinv_a, hinv_b]; linarith only [hterm1, h10_lt]
      exact (inv_lt_inv₀ hvb_pos hva_pos).mp hinv_lt
  have hstep2 : StrictMonoOn close2LegGV1 (Set.Ici (3 / Real.sqrt 2)) := by
    intro a ha b hb hlt
    have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have ha' : 3 / Real.sqrt 2 ≤ a := ha
    have ha_lo : Real.sqrt (1 / 2) ≤ a := by
      have : Real.sqrt (1 / 2) ≤ 3 / Real.sqrt 2 := by
        rw [le_div_iff₀ h2p, ← Real.sqrt_mul (by norm_num)]; norm_num
      exact this.trans ha'
    have hb_lo : Real.sqrt (1 / 2) ≤ b := le_trans ha_lo hlt.le
    have ha_sq : 9 / 2 ≤ a ^ 2 := by
      have h := mul_le_mul_of_nonneg_left ha' h2p.le
      rw [mul_div_cancel₀ (3 : ℝ) h2p.ne'] at h
      have hsq' : 9 ≤ (Real.sqrt 2 * a) ^ 2 := by nlinarith only [h]
      rw [mul_pow, h2sq] at hsq'
      linarith only [hsq']
    have hb_sq : 9 / 2 < b ^ 2 := by nlinarith only [ha_sq, hlt, ha_lo, Real.sqrt_nonneg (1 / 2)]
    have hga : close2G0 a = -3 / 2 := close2G0_eq_neg_three_halves (by linarith only [ha_sq])
    have hgb : close2G0 b = -3 / 2 := close2G0_eq_neg_three_halves (by linarith only [hb_sq])
    have hsa := close2LegGS_bounds ha_lo
    have hsb := close2LegGS_bounds hb_lo
    have hra_pos : 0 < close2LegGR a := close2G0_rad_pos a
    have hrb_pos : 0 < close2LegGR b := close2G0_rad_pos b
    have hr_lt : close2LegGR a < close2LegGR b := close2LegGR_strictMono ha_lo hb_lo hlt
    have hsa_ge : close2SCrit ≤ close2LegGS a := by
      rcases eq_or_lt_of_le ha' with rfl | hgt
      · have hr_eq : close2LegGR (3 / Real.sqrt 2) = 3 * Real.sqrt 3 / 2 := by
          unfold close2LegGR
          rw [hga, div_pow, h2sq, show (3 : ℝ) ^ 2 / 2 + (-3 / 2 : ℝ) ^ 2 = 27 / 4 by ring,
            Real.sqrt_div (by norm_num),
            show Real.sqrt 27 = 3 * Real.sqrt 3 by
              rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)],
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        unfold close2LegGS close2SCrit; rw [hga, hr_eq]
        have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have hEq : (-3 / 2 : ℝ) / (3 * Real.sqrt 3 / 2) = -1 / Real.sqrt 3 := by
          field_simp [h3p.ne']
        rw [hEq]
      · exact ((close2LegGS_gt_crit_iff ha_lo).mpr hgt).le
    have hsb_ge : close2SCrit ≤ close2LegGS b :=
      ((close2LegGS_gt_crit_iff hb_lo).mpr (lt_of_le_of_lt ha' hlt)).le
    have hs_lt : close2LegGS a < close2LegGS b := by
      unfold close2LegGS; rw [hga, hgb, div_lt_div_iff₀ hra_pos hrb_pos]; linarith only [hr_lt]
    have hρ_gt : close2RhoLens (close2LegGS b) < close2RhoLens (close2LegGS a) :=
      strictAntiOn_close2RhoLens ⟨hsa_ge, hsa.2.le⟩ ⟨hsb_ge, hsb.2.le⟩ hs_lt
    have hρa_lt1 := close2RhoLens_lt_one hsa.1.le (by linarith only [hsa.2])
    have hρb_lt1 := close2RhoLens_lt_one hsb.1.le (by linarith only [hsb.2])
    unfold close2LegGV1
    rw [close2V1OfRS_eq_outer hsa.1.le (by linarith only [hsa.2]) (close2LegGR_ge_rho ha_lo),
      close2V1OfRS_eq_outer hsb.1.le (by linarith only [hsb.2]) (close2LegGR_ge_rho hb_lo)]
    split_ifs with ha10 hb10 hb10
    · rw [div_lt_div_iff₀ (by linarith only [hρa_lt1]) (by linarith only [hρb_lt1])]
      nlinarith only [hr_lt, hρ_gt, ha10, hb10, hρa_lt1, hρb_lt1]
    · have h1 : (close2LegGR a - close2RhoLens (close2LegGS a)) / (10 - close2RhoLens (close2LegGS a)) ≤ 1 :=
        (div_le_one (by linarith only [hρa_lt1])).mpr (by linarith only [ha10])
      linarith only [h1, hb10]
    · linarith only [hr_lt, ha10, hb10]
    · linarith only [hr_lt]
  intro a ha b hb hlt
  rcases le_or_gt b (3 / Real.sqrt 2) with hb' | hb'
  · exact hstep1 ⟨ha, hlt.le.trans hb'⟩ ⟨hb, hb'⟩ hlt
  · rcases le_or_gt (3 / Real.sqrt 2) a with ha' | ha'
    · exact hstep2 ha' (ha'.trans hlt.le) hlt
    · exact lt_trans (hstep1 ⟨ha, ha'.le⟩ ⟨by
        have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        rw [le_div_iff₀ h2p, ← Real.sqrt_mul (by norm_num)]; norm_num, le_rfl⟩ ha')
        (hstep2 (mem_Ici.mpr le_rfl) hb'.le hb')

private lemma continuousOn_close2LegFV1 :
    ContinuousOn close2LegFV1 (Set.Icc (Real.sqrt (1 / 2)) close2W0FMax) := by
  have hFR : Continuous close2LegFR :=
    Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)
  have hFS : Continuous close2LegFS :=
    continuous_const.div (continuous_const.mul hFR) (fun w => (by linarith only [close2LegFR_pos w]))
  exact continuousOn_close2V1OfRS.comp (hFR.continuousOn.prodMk hFS.continuousOn) fun w hw =>
    ⟨trivial, (by linarith only [(close2LegFS_bounds hw.1).1, close2SCrit_bounds.1]),
      (close2LegFS_bounds hw.1).2.le.trans (by norm_num)⟩

private lemma continuousOn_close2LegGV1 :
    ContinuousOn close2LegGV1 (Set.Icc (Real.sqrt (1 / 2)) close2W0GMax) := by
  have hGR : Continuous close2LegGR :=
    Real.continuous_sqrt.comp ((continuous_id.pow 2).add (contDiff_close2G0.continuous.pow 2))
  have hGS : Continuous close2LegGS :=
    contDiff_close2G0.continuous.div hGR (fun w => (close2G0_rad_pos w).ne')
  exact continuousOn_close2V1OfRS.comp (hGR.continuousOn.prodMk hGS.continuousOn) fun w hw =>
    ⟨trivial, (close2LegGS_bounds hw.1).1.le, (close2LegGS_bounds hw.1).2.le.trans (by norm_num)⟩

/-- Homeomorphism `[0, 9/8] ≃ₜ [√(1/2), close2W0FMax]` inverting `close2LegFV1`. -/
def close2W0FHomeo : Set.Icc (0 : ℝ) (9 / 8) ≃ₜ Set.Icc (Real.sqrt (1 / 2)) close2W0FMax :=
  let e : Set.Icc (Real.sqrt (1 / 2)) close2W0FMax ≃ Set.Icc (0 : ℝ) (9 / 8) :=
    Equiv.ofBijective
      (fun w => ⟨close2LegFV1 w.1,
        close2LegFV1_start ▸ strictMonoOn_close2LegFV1.monotoneOn (mem_Ici.mpr le_rfl) w.2.1 w.2.1,
        close2LegFV1_end ▸ strictMonoOn_close2LegFV1.monotoneOn w.2.1 close2W0FMax_gt.le w.2.2⟩)
      ⟨fun a b hab => Subtype.ext (strictMonoOn_close2LegFV1.injOn a.2.1 b.2.1 (congrArg Subtype.val hab)),
       fun y => by
         have hmem : y.1 ∈ Set.Icc (close2LegFV1 (Real.sqrt (1 / 2))) (close2LegFV1 close2W0FMax) := by
           rw [close2LegFV1_start, close2LegFV1_end]; exact y.2
         obtain ⟨w, hw, hEq⟩ := intermediate_value_Icc close2W0FMax_gt.le continuousOn_close2LegFV1 hmem
         exact ⟨⟨w, hw⟩, Subtype.ext hEq⟩⟩
  have hcont : Continuous e :=
    Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.mp continuousOn_close2LegFV1) _
  (Continuous.homeoOfEquivCompactToT2 (f := e) hcont).symm

/-- Homeomorphism `[0, 9/8] ≃ₜ [√(1/2), close2W0GMax]` inverting `close2LegGV1`. -/
def close2W0GHomeo : Set.Icc (0 : ℝ) (9 / 8) ≃ₜ Set.Icc (Real.sqrt (1 / 2)) close2W0GMax :=
  let e : Set.Icc (Real.sqrt (1 / 2)) close2W0GMax ≃ Set.Icc (0 : ℝ) (9 / 8) :=
    Equiv.ofBijective
      (fun w => ⟨close2LegGV1 w.1,
        close2LegGV1_start ▸ strictMonoOn_close2LegGV1.monotoneOn (mem_Ici.mpr le_rfl) w.2.1 w.2.1,
        close2LegGV1_end ▸ strictMonoOn_close2LegGV1.monotoneOn w.2.1 close2W0GMax_gt.le w.2.2⟩)
      ⟨fun a b hab => Subtype.ext (strictMonoOn_close2LegGV1.injOn a.2.1 b.2.1 (congrArg Subtype.val hab)),
       fun y => by
         have hmem : y.1 ∈ Set.Icc (close2LegGV1 (Real.sqrt (1 / 2))) (close2LegGV1 close2W0GMax) := by
           rw [close2LegGV1_start, close2LegGV1_end]; exact y.2
         obtain ⟨w, hw, hEq⟩ := intermediate_value_Icc close2W0GMax_gt.le continuousOn_close2LegGV1 hmem
         exact ⟨⟨w, hw⟩, Subtype.ext hEq⟩⟩
  have hcont : Continuous e :=
    Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.mp continuousOn_close2LegGV1) _
  (Continuous.homeoOfEquivCompactToT2 (f := e) hcont).symm

/-- Clamped continuous functions `s_F(v₁)` and `s_G(v₁)` on `ℝ` (equal to `close2SCrit` for `v₁ ≤ 0`). -/
def close2W0FOfV1 (v₁ : ℝ) : ℝ :=
  (close2W0FHomeo ⟨max 0 (min (9 / 8) v₁), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩).1

def close2W0GOfV1 (v₁ : ℝ) : ℝ :=
  (close2W0GHomeo ⟨max 0 (min (9 / 8) v₁), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩).1

def close2SFOfV1 (v₁ : ℝ) : ℝ := close2LegFS (close2W0FOfV1 v₁)
def close2SGOfV1 (v₁ : ℝ) : ℝ := close2LegGS (close2W0GOfV1 v₁)

lemma continuous_close2W0FOfV1 : Continuous close2W0FOfV1 :=
  continuous_subtype_val.comp (close2W0FHomeo.continuous.comp
    (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _))

lemma continuous_close2W0GOfV1 : Continuous close2W0GOfV1 :=
  continuous_subtype_val.comp (close2W0GHomeo.continuous.comp
    (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _))

lemma continuous_close2SFOfV1 : Continuous close2SFOfV1 := by
  unfold close2SFOfV1 close2LegFS
  have hFR : Continuous close2LegFR :=
    Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)
  exact continuous_const.div (continuous_const.mul (hFR.comp continuous_close2W0FOfV1))
    (fun v => by linarith only [close2LegFR_pos (close2W0FOfV1 v)])

lemma continuous_close2SGOfV1 : Continuous close2SGOfV1 := by
  unfold close2SGOfV1 close2LegGS
  have hGR : Continuous close2LegGR :=
    Real.continuous_sqrt.comp ((continuous_id.pow 2).add (contDiff_close2G0.continuous.pow 2))
  exact (contDiff_close2G0.continuous.comp continuous_close2W0GOfV1).div
    (hGR.comp continuous_close2W0GOfV1) (fun v => (close2G0_rad_pos _).ne')

lemma close2W0FOfV1_mem (v₁ : ℝ) : close2W0FOfV1 v₁ ∈ Set.Icc (Real.sqrt (1 / 2)) close2W0FMax :=
  (close2W0FHomeo _).2

lemma close2W0GOfV1_mem (v₁ : ℝ) : close2W0GOfV1 v₁ ∈ Set.Icc (Real.sqrt (1 / 2)) close2W0GMax :=
  (close2W0GHomeo _).2

private lemma close2W0FHomeo_symm_apply (w : Set.Icc (Real.sqrt (1 / 2)) close2W0FMax) :
    (close2W0FHomeo.symm w).1 = close2LegFV1 w.1 := rfl

private lemma close2W0GHomeo_symm_apply (w : Set.Icc (Real.sqrt (1 / 2)) close2W0GMax) :
    (close2W0GHomeo.symm w).1 = close2LegGV1 w.1 := rfl

lemma close2LegFV1_close2W0FOfV1 {v₁ : ℝ} (h0 : 0 ≤ v₁) (h1 : v₁ ≤ 9 / 8) :
    close2LegFV1 (close2W0FOfV1 v₁) = v₁ := by
  unfold close2W0FOfV1
  have hEq : max 0 (min (9 / 8) v₁) = v₁ := by rw [min_eq_right h1, max_eq_right h0]
  have h := congrArg Subtype.val
    (close2W0FHomeo.symm_apply_apply ⟨max 0 (min (9 / 8) v₁), le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩)
  rw [close2W0FHomeo_symm_apply] at h
  exact h.trans hEq

lemma close2LegGV1_close2W0GOfV1 {v₁ : ℝ} (h0 : 0 ≤ v₁) (h1 : v₁ ≤ 9 / 8) :
    close2LegGV1 (close2W0GOfV1 v₁) = v₁ := by
  unfold close2W0GOfV1
  have hEq : max 0 (min (9 / 8) v₁) = v₁ := by rw [min_eq_right h1, max_eq_right h0]
  have h := congrArg Subtype.val
    (close2W0GHomeo.symm_apply_apply ⟨max 0 (min (9 / 8) v₁), le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩)
  rw [close2W0GHomeo_symm_apply] at h
  exact h.trans hEq

lemma close2W0FOfV1_nonpos {v₁ : ℝ} (hv : v₁ ≤ 0) : close2W0FOfV1 v₁ = Real.sqrt (1 / 2) := by
  have hEq : max (0 : ℝ) (min (9 / 8) v₁) = 0 := by
    rw [min_eq_right (by linarith only [hv]), max_eq_left hv]
  have h := congrArg Subtype.val
    (close2W0FHomeo.symm_apply_apply ⟨max 0 (min (9 / 8) v₁), le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩)
  rw [close2W0FHomeo_symm_apply] at h
  have h0 : close2LegFV1 (close2W0FOfV1 v₁) = close2LegFV1 (Real.sqrt (1 / 2)) := by
    rw [close2LegFV1_start]; exact h.trans hEq
  exact strictMonoOn_close2LegFV1.injOn (close2W0FOfV1_mem v₁).1 (mem_Ici.mpr le_rfl) h0

lemma close2W0GOfV1_nonpos {v₁ : ℝ} (hv : v₁ ≤ 0) : close2W0GOfV1 v₁ = Real.sqrt (1 / 2) := by
  have hEq : max (0 : ℝ) (min (9 / 8) v₁) = 0 := by
    rw [min_eq_right (by linarith only [hv]), max_eq_left hv]
  have h := congrArg Subtype.val
    (close2W0GHomeo.symm_apply_apply ⟨max 0 (min (9 / 8) v₁), le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩)
  rw [close2W0GHomeo_symm_apply] at h
  have h0 : close2LegGV1 (close2W0GOfV1 v₁) = close2LegGV1 (Real.sqrt (1 / 2)) := by
    rw [close2LegGV1_start]; exact h.trans hEq
  exact strictMonoOn_close2LegGV1.injOn (close2W0GOfV1_mem v₁).1 (mem_Ici.mpr le_rfl) h0

lemma close2SFOfV1_nonpos {v₁ : ℝ} (hv : v₁ ≤ 0) : close2SFOfV1 v₁ = close2SCrit := by
  unfold close2SFOfV1; rw [close2W0FOfV1_nonpos hv]
  unfold close2LegFS close2SCrit; rw [close2LegFR_sqrt_half]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']

lemma close2SGOfV1_nonpos {v₁ : ℝ} (hv : v₁ ≤ 0) : close2SGOfV1 v₁ = close2SCrit := by
  unfold close2SGOfV1; rw [close2W0GOfV1_nonpos hv]; exact close2STop_sqrt_half

lemma close2SFOfV1_bounds (v₁ : ℝ) : close2SCrit ≤ close2SFOfV1 v₁ ∧ close2SFOfV1 v₁ < 0 :=
  close2LegFS_bounds (close2W0FOfV1_mem v₁).1

lemma close2SGOfV1_bounds (v₁ : ℝ) : -1 < close2SGOfV1 v₁ ∧ close2SGOfV1 v₁ < 0 :=
  close2LegGS_bounds (close2W0GOfV1_mem v₁).1

/-- **5-line exact separation theorem**: `-1 < close2SGOfV1 v₁ < close2SFOfV1 v₁ < 0` for all `v₁ ∈ (0, 9/8]`! -/
theorem close2SGOfV1_lt_close2SFOfV1 {v₁ : ℝ} (h0 : 0 < v₁) (h1 : v₁ ≤ 9 / 8) :
    close2SGOfV1 v₁ < close2SFOfV1 v₁ := by
  by_contra hle; push Not at hle
  set wF := close2W0FOfV1 v₁
  set wG := close2W0GOfV1 v₁
  have hwF_ge := (close2W0FOfV1_mem v₁).1
  have hwG_ge := (close2W0GOfV1_mem v₁).1
  have hwF_gt : Real.sqrt (1 / 2) < wF := by
    rcases eq_or_lt_of_le hwF_ge with hEq | hgt
    · have hv := close2LegFV1_close2W0FOfV1 h0.le h1
      rw [← hEq, close2LegFV1_start] at hv; linarith only [hv, h0]
    · exact hgt
  have hsF_gt_crit : close2SCrit < close2SFOfV1 v₁ := by
    have hr_gt : Real.sqrt 3 / 2 < close2LegFR wF := by
      rw [← close2LegFR_sqrt_half]; unfold close2LegFR
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith only [hwF_gt, Real.sqrt_nonneg (1 / 2)])
    have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    unfold close2SFOfV1 close2LegFS close2SCrit
    rw [div_lt_div_iff₀ h3p (by linarith only [close2LegFR_pos wF])]
    linarith only [hr_gt]
  have hsG_gt_crit : close2SCrit < close2LegGS wG := lt_of_lt_of_le hsF_gt_crit hle
  have hwG_gt : 3 / Real.sqrt 2 < wG := (close2LegGS_gt_crit_iff hwG_ge).mp hsG_gt_crit
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hwG_sq : 9 / 2 < wG ^ 2 := by
    have h := mul_lt_mul_of_pos_left hwG_gt h2p
    rw [mul_div_cancel₀ (3 : ℝ) h2p.ne'] at h
    have hsq' : 9 < (Real.sqrt 2 * wG) ^ 2 := by nlinarith only [h]
    rw [mul_pow, h2sq] at hsq'
    linarith only [hsq']
  have hgG : close2G0 wG = -3 / 2 := close2G0_eq_neg_three_halves (by linarith only [hwG_sq])
  have hrF_pos : 0 < close2LegFR wF := close2LegFR_pos wF
  have hrG_pos : 0 < close2LegGR wG := close2G0_rad_pos wG
  have hrG_ge_3rF : 3 * close2LegFR wF ≤ close2LegGR wG := by
    have h : -1 / (2 * close2LegFR wF) ≤ (-3 / 2) / close2LegGR wG := by
      change -1 / (2 * close2LegFR wF) ≤ close2G0 wG / close2LegGR wG at hle
      rwa [hgG] at hle
    rw [div_le_div_iff₀ (by linarith only [hrF_pos]) hrG_pos] at h
    linarith only [h]
  have hr_lt : close2LegFR wF < close2LegGR wG := by linarith only [hrG_ge_3rF, hrF_pos]
  have hsF_b := close2SFOfV1_bounds v₁
  have hsG_b := close2SGOfV1_bounds v₁
  have hsF_lo : -1 ≤ close2LegFS wF := by
    have : close2SCrit ≤ close2LegFS wF := hsF_b.1
    linarith only [this, close2SCrit_bounds.1]
  have hsF_hi : close2LegFS wF ≤ 1 := by
    have : close2LegFS wF < 0 := hsF_b.2
    linarith only [this]
  have hsG_lo : -1 ≤ close2LegGS wG := hsG_b.1.le
  have hsG_hi : close2LegGS wG ≤ 1 := by
    have : close2LegGS wG < 0 := hsG_b.2
    linarith only [this]
  have hρ_le : close2RhoLens (close2LegGS wG) ≤ close2RhoLens (close2LegFS wF) :=
    strictAntiOn_close2RhoLens.antitoneOn ⟨hsF_b.1, hsF_b.2.le⟩ ⟨hsG_gt_crit.le, hsG_b.2.le⟩ hle
  have hρF_le : close2RhoLens (close2LegFS wF) ≤ close2LegFR wF := by
    have h := (close2RhoLens_bounds hsF_lo hsF_hi).2
    have hge : Real.sqrt 3 / 2 ≤ close2LegFR wF := by
      rw [← close2LegFR_sqrt_half]; unfold close2LegFR
      exact Real.sqrt_le_sqrt (by nlinarith only [hwF_ge, Real.sqrt_nonneg (1 / 2)])
    exact h.trans hge
  have hρF_lt1 := close2RhoLens_lt_one hsF_lo hsF_hi
  have hρG_lt1 := close2RhoLens_lt_one hsG_lo hsG_hi
  have hvF := close2LegFV1_close2W0FOfV1 h0.le h1
  have hvG := close2LegGV1_close2W0GOfV1 h0.le h1
  change close2V1OfRS (close2LegFR wF) (close2LegFS wF) = v₁ at hvF
  change close2V1OfRS (close2LegGR wG) (close2LegGS wG) = v₁ at hvG
  have hv_lt : close2V1OfRS (close2LegFR wF) (close2LegFS wF) <
      close2V1OfRS (close2LegGR wG) (close2LegGS wG) := by
    rw [close2V1OfRS_eq_outer hsF_lo hsF_hi hρF_le,
      close2V1OfRS_eq_outer hsG_lo hsG_hi (close2LegGR_ge_rho hwG_ge)]
    split_ifs with hF10 hG10 hG10
    · rw [div_lt_div_iff₀ (by linarith only [hρF_lt1]) (by linarith only [hρG_lt1])]
      nlinarith only [hr_lt, hρ_le, hF10, hG10, hρF_lt1, hρG_lt1]
    · have hle1 : (close2LegFR wF - close2RhoLens (close2LegFS wF)) /
          (10 - close2RhoLens (close2LegFS wF)) ≤ 1 :=
        (div_le_one (by linarith only [hρF_lt1])).mpr (by linarith only [hF10])
      linarith only [hle1, hG10]
    · linarith only [hr_lt, hF10, hG10]
    · linarith only [hr_lt]
  rw [hvF, hvG] at hv_lt
  exact lt_irrefl _ hv_lt

attribute [irreducible] close2W0FOfV1 close2W0GOfV1

end OuterLegs

/-! ## Section 5: Angular Map `close2AngMap` / `close2AngInv` and Circle Lift -/

section AngularMap

/-- Target half-width `t(v₁) = max 0 (min (9/8) v₁) / 4 ∈ [0, 9/32]`. -/
def close2AngT (v₁ : ℝ) : ℝ := max 0 (min (9 / 8) v₁) / 4

lemma continuous_close2AngT : Continuous close2AngT :=
  (continuous_const.max (continuous_const.min continuous_id)).div_const 4

lemma close2AngT_bounds (v₁ : ℝ) : 0 ≤ close2AngT v₁ ∧ close2AngT v₁ ≤ 9 / 32 := by
  unfold close2AngT
  constructor
  · exact div_nonneg (le_max_left _ _) (by norm_num)
  · have h : max (0 : ℝ) (min (9 / 8) v₁) ≤ 9 / 8 := max_le (by norm_num) (min_le_left _ _)
    linarith only [h]

lemma close2AngT_eq_zero {v₁ : ℝ} (hv : v₁ ≤ 0) : close2AngT v₁ = 0 := by
  unfold close2AngT
  rw [min_eq_right (by linarith only [hv]), max_eq_left hv, zero_div]

lemma close2AngT_eq_div_four {v₁ : ℝ} (h0 : 0 ≤ v₁) (h1 : v₁ ≤ 9 / 8) :
    close2AngT v₁ = v₁ / 4 := by
  unfold close2AngT; rw [min_eq_right h1, max_eq_right h0]

/-- Forward angular map `s ∈ [-1, 1] ↦ s' ∈ [-1, 1]` sending `[-1, s_G, s_F, 1]` piecewise-linearly
onto `[-1, -t(v₁), +t(v₁), 1]`. -/
def close2AngMap (v₁ s : ℝ) : ℝ :=
  if s ≤ close2SGOfV1 v₁ then
    -1 + (1 - close2AngT v₁) * (s + 1) / (close2SGOfV1 v₁ + 1)
  else if close2SFOfV1 v₁ ≤ s then
    close2AngT v₁ + (1 - close2AngT v₁) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁)
  else
    -close2AngT v₁ + (2 * close2AngT v₁) * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁)

/-- Exact inverse angular map `s' ∈ [-1, 1] ↦ s ∈ [-1, 1]`. -/
def close2AngInv (v₁ s' : ℝ) : ℝ :=
  if s' ≤ -close2AngT v₁ then
    -1 + (close2SGOfV1 v₁ + 1) * (s' + 1) / (1 - close2AngT v₁)
  else if close2AngT v₁ ≤ s' then
    close2SFOfV1 v₁ + (1 - close2SFOfV1 v₁) * (s' - close2AngT v₁) / (1 - close2AngT v₁)
  else
    close2SGOfV1 v₁ + (close2SFOfV1 v₁ - close2SGOfV1 v₁) * (s' + close2AngT v₁) / (2 * close2AngT v₁)

private lemma close2SG_le_close2SF_all (v₁ : ℝ) : close2SGOfV1 v₁ ≤ close2SFOfV1 v₁ := by
  by_cases h0 : v₁ ≤ 0
  · rw [close2SGOfV1_nonpos h0, close2SFOfV1_nonpos h0]
  · push Not at h0
    by_cases h1 : v₁ ≤ 9 / 8
    · exact (close2SGOfV1_lt_close2SFOfV1 h0 h1).le
    · push Not at h1
      have hG : close2SGOfV1 v₁ = close2SGOfV1 (9 / 8) := by
        unfold close2SGOfV1; congr 1
        unfold close2W0GOfV1
        have hEq : max (0 : ℝ) (min (9 / 8) v₁) = max (0 : ℝ) (min (9 / 8) (9 / 8)) := by
          rw [min_eq_left h1.le, min_self]
        congr 2; exact Subtype.ext hEq
      have hF : close2SFOfV1 v₁ = close2SFOfV1 (9 / 8) := by
        unfold close2SFOfV1; congr 1
        unfold close2W0FOfV1
        have hEq : max (0 : ℝ) (min (9 / 8) v₁) = max (0 : ℝ) (min (9 / 8) (9 / 8)) := by
          rw [min_eq_left h1.le, min_self]
        congr 2; exact Subtype.ext hEq
      rw [hG, hF]
      exact (close2SGOfV1_lt_close2SFOfV1 (by norm_num) le_rfl).le

private lemma close2SG_lt_close2SF_of_pos {v₁ : ℝ} (h0 : 0 < v₁) :
    close2SGOfV1 v₁ < close2SFOfV1 v₁ := by
  by_cases h1 : v₁ ≤ 9 / 8
  · exact close2SGOfV1_lt_close2SFOfV1 h0 h1
  · push Not at h1
    have hG : close2SGOfV1 v₁ = close2SGOfV1 (9 / 8) := by
      unfold close2SGOfV1; congr 1; unfold close2W0GOfV1
      have hEq : max (0 : ℝ) (min (9 / 8) v₁) = max (0 : ℝ) (min (9 / 8) (9 / 8)) := by
        rw [min_eq_left h1.le, min_self]
      congr 2; exact Subtype.ext hEq
    have hF : close2SFOfV1 v₁ = close2SFOfV1 (9 / 8) := by
      unfold close2SFOfV1; congr 1; unfold close2W0FOfV1
      have hEq : max (0 : ℝ) (min (9 / 8) v₁) = max (0 : ℝ) (min (9 / 8) (9 / 8)) := by
        rw [min_eq_left h1.le, min_self]
      congr 2; exact Subtype.ext hEq
    rw [hG, hF]; exact close2SGOfV1_lt_close2SFOfV1 (by norm_num) le_rfl

lemma close2AngMap_neg_one (v₁ : ℝ) : close2AngMap v₁ (-1) = -1 := by
  unfold close2AngMap
  rw [if_pos (close2SGOfV1_bounds v₁).1.le]
  ring

lemma close2AngMap_one (v₁ : ℝ) : close2AngMap v₁ 1 = 1 := by
  have hGb := close2SGOfV1_bounds v₁
  have hFb := close2SFOfV1_bounds v₁
  have h1F : 1 - close2SFOfV1 v₁ ≠ 0 := by linarith only [hFb.2]
  unfold close2AngMap
  rw [if_neg (by linarith only [hGb.2]), if_pos (by linarith only [hFb.2]),
    mul_div_cancel_right₀ _ h1F]
  ring

lemma close2AngMap_bounds {v₁ s : ℝ} (hlo : -1 ≤ s) (hhi : s ≤ 1) :
    -1 ≤ close2AngMap v₁ s ∧ close2AngMap v₁ s ≤ 1 := by
  have hGb := close2SGOfV1_bounds v₁
  have hFb := close2SFOfV1_bounds v₁
  have hTb := close2AngT_bounds v₁
  have hGF := close2SG_le_close2SF_all v₁
  unfold close2AngMap
  split_ifs with h1 h2
  · have hpos : 0 < close2SGOfV1 v₁ + 1 := by linarith only [hGb.1]
    have hq0 : 0 ≤ (1 - close2AngT v₁) * (s + 1) / (close2SGOfV1 v₁ + 1) :=
      div_nonneg (mul_nonneg (by linarith only [hTb.2]) (by linarith only [hlo])) hpos.le
    have hq1 : (1 - close2AngT v₁) * (s + 1) / (close2SGOfV1 v₁ + 1) ≤ 1 - close2AngT v₁ := by
      rw [div_le_iff₀ hpos]; nlinarith only [h1, hTb.2]
    constructor <;> linarith only [hq0, hq1, hTb.1]
  · have hpos : 0 < 1 - close2SFOfV1 v₁ := by linarith only [hFb.2]
    have hq0 : 0 ≤ (1 - close2AngT v₁) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) :=
      div_nonneg (mul_nonneg (by linarith only [hTb.2]) (by linarith only [h2])) hpos.le
    have hq1 : (1 - close2AngT v₁) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) ≤ 1 - close2AngT v₁ := by
      rw [div_le_iff₀ hpos]; nlinarith only [hhi, hTb.2]
    constructor <;> linarith only [hq0, hq1, hTb.1]
  · have hpos : 0 < close2SFOfV1 v₁ - close2SGOfV1 v₁ := by linarith only [h1, h2]
    have hq0 : 0 ≤ 2 * close2AngT v₁ * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) :=
      div_nonneg (mul_nonneg (by linarith only [hTb.1]) (by linarith only [h1])) hpos.le
    have hq1 : 2 * close2AngT v₁ * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) ≤
        2 * close2AngT v₁ := by
      rw [div_le_iff₀ hpos]; nlinarith only [h2, hTb.1]
    constructor <;> linarith only [hq0, hq1, hTb.2]

lemma close2AngInv_bounds {v₁ s' : ℝ} (hlo : -1 ≤ s') (hhi : s' ≤ 1) :
    -1 ≤ close2AngInv v₁ s' ∧ close2AngInv v₁ s' ≤ 1 := by
  have hGb := close2SGOfV1_bounds v₁
  have hFb := close2SFOfV1_bounds v₁
  have hTb := close2AngT_bounds v₁
  have hGF := close2SG_le_close2SF_all v₁
  have hd : 0 < 1 - close2AngT v₁ := by linarith only [hTb.2]
  unfold close2AngInv
  split_ifs with h1 h2
  · have hq0 : 0 ≤ (close2SGOfV1 v₁ + 1) * (s' + 1) / (1 - close2AngT v₁) :=
      div_nonneg (mul_nonneg (by linarith only [hGb.1]) (by linarith only [hlo])) hd.le
    have hq1 : (close2SGOfV1 v₁ + 1) * (s' + 1) / (1 - close2AngT v₁) ≤ close2SGOfV1 v₁ + 1 := by
      rw [div_le_iff₀ hd]; nlinarith only [h1, hGb.1]
    constructor <;> linarith only [hq0, hq1, hGb.2]
  · have hq0 : 0 ≤ (1 - close2SFOfV1 v₁) * (s' - close2AngT v₁) / (1 - close2AngT v₁) :=
      div_nonneg (mul_nonneg (by linarith only [hFb.2]) (by linarith only [h2])) hd.le
    have hq1 : (1 - close2SFOfV1 v₁) * (s' - close2AngT v₁) / (1 - close2AngT v₁) ≤ 1 - close2SFOfV1 v₁ := by
      rw [div_le_iff₀ hd]; nlinarith only [hhi, hFb.2]
    constructor <;> linarith only [hq0, hq1, hFb.1, close2SCrit_bounds.1]
  · have ht_pos : 0 < close2AngT v₁ := by linarith only [h1, h2]
    have hq0 : 0 ≤ (close2SFOfV1 v₁ - close2SGOfV1 v₁) * (s' + close2AngT v₁) / (2 * close2AngT v₁) :=
      div_nonneg (mul_nonneg (by linarith only [hGF]) (by linarith only [h1])) (by linarith only [ht_pos])
    have hq1 : (close2SFOfV1 v₁ - close2SGOfV1 v₁) * (s' + close2AngT v₁) / (2 * close2AngT v₁) ≤
        close2SFOfV1 v₁ - close2SGOfV1 v₁ := by
      rw [div_le_iff₀ (by linarith only [ht_pos])]; nlinarith only [h2, hGF]
    constructor <;> linarith only [hq0, hq1, hGb.1, hFb.2]

lemma close2AngInv_close2AngMap (v₁ s : ℝ) : close2AngInv v₁ (close2AngMap v₁ s) = s := by
  have hGb := close2SGOfV1_bounds v₁
  have hFb := close2SFOfV1_bounds v₁
  have hTb := close2AngT_bounds v₁
  have hd : 0 < 1 - close2AngT v₁ := by linarith only [hTb.2]
  have hG1 : 0 < close2SGOfV1 v₁ + 1 := by linarith only [hGb.1]
  have h1F : 0 < 1 - close2SFOfV1 v₁ := by linarith only [hFb.2]
  unfold close2AngMap
  split_ifs with h1 h2 <;> unfold close2AngInv
  · have hle : -1 + (1 - close2AngT v₁) * (s + 1) / (close2SGOfV1 v₁ + 1) ≤ -close2AngT v₁ := by
      have : (1 - close2AngT v₁) * (s + 1) / (close2SGOfV1 v₁ + 1) ≤ 1 - close2AngT v₁ :=
        (div_le_iff₀ hG1).mpr (by nlinarith only [h1, hd])
      linarith only [this]
    rw [if_pos hle]
    field_simp [hd.ne', hG1.ne']; ring
  · have hgt : -close2AngT v₁ < close2AngT v₁ +
        (1 - close2AngT v₁) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) := by
      have hnn : 0 ≤ (1 - close2AngT v₁) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) :=
        div_nonneg (mul_nonneg hd.le (by linarith only [h2])) h1F.le
      by_cases ht0 : close2AngT v₁ = 0
      · have hv_le : v₁ ≤ 0 := by
          by_contra hv; push Not at hv
          unfold close2AngT at ht0
          have hpos : 0 < min (9 / 8) v₁ := lt_min (by norm_num) hv
          have : 0 < max (0 : ℝ) (min (9 / 8) v₁) / 4 := div_pos (lt_of_lt_of_le hpos (le_max_right _ _)) (by norm_num)
          linarith only [this, ht0]
        rw [close2SGOfV1_nonpos hv_le] at h1
        rw [close2SFOfV1_nonpos hv_le] at h2 ⊢
        have hpos : 0 < (1 - close2AngT v₁) * (s - close2SCrit) / (1 - close2SCrit) :=
          div_pos (mul_pos hd (by linarith only [h1])) (by linarith only [close2SCrit_bounds.2])
        linarith only [ht0, hpos]
      · have htp : 0 < close2AngT v₁ := lt_of_le_of_ne hTb.1 (Ne.symm ht0)
        linarith only [htp, hnn]
    have hge : close2AngT v₁ ≤ close2AngT v₁ +
        (1 - close2AngT v₁) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) := by
      have hnn : 0 ≤ (1 - close2AngT v₁) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) :=
        div_nonneg (mul_nonneg hd.le (by linarith only [h2])) h1F.le
      linarith only [hnn]
    rw [if_neg (not_le.mpr hgt), if_pos hge]
    field_simp [hd.ne', h1F.ne']; ring
  · have hFG : 0 < close2SFOfV1 v₁ - close2SGOfV1 v₁ := by linarith only [h1, h2]
    have hv_pos : 0 < v₁ := by
      by_contra hv; push Not at hv
      rw [close2SGOfV1_nonpos hv, close2SFOfV1_nonpos hv] at hFG; linarith only [hFG]
    have htp : 0 < close2AngT v₁ := by
      unfold close2AngT
      exact div_pos (lt_of_lt_of_le (lt_min (by norm_num) hv_pos) (le_max_right _ _)) (by norm_num)
    have hgt : -close2AngT v₁ < -close2AngT v₁ +
        2 * close2AngT v₁ * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) := by
      have : 0 < 2 * close2AngT v₁ * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) :=
        div_pos (mul_pos (by linarith only [htp]) (by linarith only [h1])) hFG
      linarith only [this]
    have hlt : -close2AngT v₁ +
        2 * close2AngT v₁ * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) <
        close2AngT v₁ := by
      have : 2 * close2AngT v₁ * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) <
          2 * close2AngT v₁ :=
        (div_lt_iff₀ hFG).mpr (by nlinarith only [h2, htp])
      linarith only [this]
    rw [if_neg (not_le.mpr hgt), if_neg (not_le.mpr hlt)]
    field_simp [hFG.ne', htp.ne']; ring

lemma close2AngMap_close2AngInv (v₁ s' : ℝ) : close2AngMap v₁ (close2AngInv v₁ s') = s' := by
  have hGb := close2SGOfV1_bounds v₁
  have hFb := close2SFOfV1_bounds v₁
  have hTb := close2AngT_bounds v₁
  have hd : 0 < 1 - close2AngT v₁ := by linarith only [hTb.2]
  have hG1 : 0 < close2SGOfV1 v₁ + 1 := by linarith only [hGb.1]
  have h1F : 0 < 1 - close2SFOfV1 v₁ := by linarith only [hFb.2]
  unfold close2AngInv
  split_ifs with h1 h2 <;> unfold close2AngMap
  · have hle : -1 + (close2SGOfV1 v₁ + 1) * (s' + 1) / (1 - close2AngT v₁) ≤ close2SGOfV1 v₁ := by
      have : (close2SGOfV1 v₁ + 1) * (s' + 1) / (1 - close2AngT v₁) ≤ close2SGOfV1 v₁ + 1 :=
        (div_le_iff₀ hd).mpr (by nlinarith only [h1, hG1])
      linarith only [this]
    rw [if_pos hle]
    field_simp [hd.ne', hG1.ne']; ring
  · have hgt : close2SGOfV1 v₁ < close2SFOfV1 v₁ +
        (1 - close2SFOfV1 v₁) * (s' - close2AngT v₁) / (1 - close2AngT v₁) := by
      have hnn : 0 ≤ (1 - close2SFOfV1 v₁) * (s' - close2AngT v₁) / (1 - close2AngT v₁) :=
        div_nonneg (mul_nonneg h1F.le (by linarith only [h2])) hd.le
      by_cases hv : v₁ ≤ 0
      · have ht0 := close2AngT_eq_zero hv
        rw [ht0] at h1 h2 ⊢
        rw [close2SGOfV1_nonpos hv, close2SFOfV1_nonpos hv]
        have hpos : 0 < (1 - close2SCrit) * (s' - 0) / (1 - 0) :=
          div_pos (mul_pos (by linarith only [close2SCrit_bounds.2]) (by linarith only [h1])) (by norm_num)
        linarith only [hpos]
      · have hFG := close2SG_lt_close2SF_of_pos (lt_of_not_ge hv)
        linarith only [hFG, hnn]
    have hge : close2SFOfV1 v₁ ≤ close2SFOfV1 v₁ +
        (1 - close2SFOfV1 v₁) * (s' - close2AngT v₁) / (1 - close2AngT v₁) := by
      have hnn : 0 ≤ (1 - close2SFOfV1 v₁) * (s' - close2AngT v₁) / (1 - close2AngT v₁) :=
        div_nonneg (mul_nonneg h1F.le (by linarith only [h2])) hd.le
      linarith only [hnn]
    rw [if_neg (not_le.mpr hgt), if_pos hge]
    field_simp [hd.ne', h1F.ne']; ring
  · have htp : 0 < close2AngT v₁ := by linarith only [h1, h2]
    have hv_pos : 0 < v₁ := by
      by_contra hv
      rw [close2AngT_eq_zero (le_of_not_gt hv)] at htp; linarith only [htp]
    have hFG : 0 < close2SFOfV1 v₁ - close2SGOfV1 v₁ :=
      sub_pos.mpr (close2SG_lt_close2SF_of_pos hv_pos)
    have hgt : close2SGOfV1 v₁ < close2SGOfV1 v₁ +
        (close2SFOfV1 v₁ - close2SGOfV1 v₁) * (s' + close2AngT v₁) / (2 * close2AngT v₁) := by
      have : 0 < (close2SFOfV1 v₁ - close2SGOfV1 v₁) * (s' + close2AngT v₁) / (2 * close2AngT v₁) :=
        div_pos (mul_pos hFG (by linarith only [h1])) (by linarith only [htp])
      linarith only [this]
    have hlt : close2SGOfV1 v₁ +
        (close2SFOfV1 v₁ - close2SGOfV1 v₁) * (s' + close2AngT v₁) / (2 * close2AngT v₁) <
        close2SFOfV1 v₁ := by
      have : (close2SFOfV1 v₁ - close2SGOfV1 v₁) * (s' + close2AngT v₁) / (2 * close2AngT v₁) <
          close2SFOfV1 v₁ - close2SGOfV1 v₁ :=
        (div_lt_iff₀ (by linarith only [htp])).mpr (by nlinarith only [h2, hFG])
      linarith only [this]
    rw [if_neg (not_le.mpr hgt), if_neg (not_le.mpr hlt)]
    field_simp [hFG.ne', htp.ne']; ring

lemma continuous_close2AngMap : Continuous (fun p : ℝ × ℝ => close2AngMap p.1 p.2) := by
  let fL : ℝ × ℝ → ℝ := fun p => -1 + (1 - close2AngT p.1) * (p.2 + 1) / (close2SGOfV1 p.1 + 1)
  let fR : ℝ × ℝ → ℝ := fun p => close2AngT p.1 + (1 - close2AngT p.1) * (p.2 - close2SFOfV1 p.1) / (1 - close2SFOfV1 p.1)
  have hfL : Continuous fL :=
    continuous_const.add (((continuous_const.sub (continuous_close2AngT.comp continuous_fst)).mul
      (continuous_snd.add continuous_const)).div
      ((continuous_close2SGOfV1.comp continuous_fst).add continuous_const)
      fun p => by linarith only [(close2SGOfV1_bounds p.1).1])
  have hfR : Continuous fR :=
    (continuous_close2AngT.comp continuous_fst).add
      (((continuous_const.sub (continuous_close2AngT.comp continuous_fst)).mul
        (continuous_snd.sub (continuous_close2SFOfV1.comp continuous_fst))).div
        (continuous_const.sub (continuous_close2SFOfV1.comp continuous_fst))
        fun p => by linarith only [(close2SFOfV1_bounds p.1).2])
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hv_pos : 0 < p.1
  · -- On the open half-plane `{q | 0 < q.1}`, `s_G < s_F`, so standard 3-piece closed gluing!
    have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have hcont : ContinuousOn (fun q : ℝ × ℝ => close2AngMap q.1 q.2) {q : ℝ × ℝ | 0 < q.1} := by
      let U := {q : ℝ × ℝ | 0 < q.1}
      rw [continuousOn_iff_continuous_domRestrict]
      let C1 : Set U := {q | q.1.2 ≤ close2SGOfV1 q.1.1}
      let C2 : Set U := {q | close2SGOfV1 q.1.1 ≤ q.1.2 ∧ q.1.2 ≤ close2SFOfV1 q.1.1}
      let C3 : Set U := {q | close2SFOfV1 q.1.1 ≤ q.1.2}
      have hG : Continuous (fun q : U => close2SGOfV1 q.1.1) :=
        continuous_close2SGOfV1.comp (continuous_fst.comp continuous_subtype_val)
      have hF : Continuous (fun q : U => close2SFOfV1 q.1.1) :=
        continuous_close2SFOfV1.comp (continuous_fst.comp continuous_subtype_val)
      have hs : Continuous (fun q : U => q.1.2) := continuous_snd.comp continuous_subtype_val
      have hC1 : IsClosed C1 := isClosed_le hs hG
      have hC2 : IsClosed C2 := (isClosed_le hG hs).inter (isClosed_le hs hF)
      have hC3 : IsClosed C3 := isClosed_le hF hs
      have hunion : C1 ∪ (C2 ∪ C3) = Set.univ := by
        ext q; simp only [C1, C2, C3, mem_union, mem_setOf_eq, mem_univ, iff_true]
        by_cases h1 : q.1.2 ≤ close2SGOfV1 q.1.1
        · exact Or.inl h1
        · by_cases h2 : q.1.2 ≤ close2SFOfV1 q.1.1
          · exact Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
          · exact Or.inr (Or.inr (le_of_not_ge h2))
      rw [← continuousOn_univ, ← hunion]
      refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hC2 hC3) hC1 (hC2.union hC3)
      · exact (hfL.comp continuous_subtype_val).continuousOn.congr fun q hq => by
          have hq' : q.1.2 ≤ close2SGOfV1 q.1.1 := hq
          change close2AngMap q.1.1 q.1.2 = fL q.1; unfold close2AngMap; rw [if_pos hq']
      · refine ContinuousOn.congr
          (f := fun q : U => -close2AngT q.1.1 +
            (2 * close2AngT q.1.1) * (q.1.2 - close2SGOfV1 q.1.1) / (close2SFOfV1 q.1.1 - close2SGOfV1 q.1.1))
          ?_ (fun q hq => by
            have hFG := close2SG_lt_close2SF_of_pos q.2
            have hG1 : close2SGOfV1 q.1.1 + 1 ≠ 0 := by linarith only [(close2SGOfV1_bounds q.1.1).1]
            have hq1 : close2SGOfV1 q.1.1 ≤ q.1.2 := hq.1
            have hq2 : q.1.2 ≤ close2SFOfV1 q.1.1 := hq.2
            change close2AngMap q.1.1 q.1.2 = _; dsimp only; unfold close2AngMap
            by_cases h1 : q.1.2 ≤ close2SGOfV1 q.1.1
            · have heq : q.1.2 = close2SGOfV1 q.1.1 := le_antisymm h1 hq1
              rw [if_pos h1, heq, sub_self, mul_zero, zero_div, add_zero, mul_div_cancel_right₀ _ hG1]; ring
            · by_cases h2 : close2SFOfV1 q.1.1 ≤ q.1.2
              · have heq : q.1.2 = close2SFOfV1 q.1.1 := le_antisymm hq2 h2
                rw [if_neg h1, if_pos h2, heq, sub_self, mul_zero, zero_div, add_zero,
                  mul_div_cancel_right₀ _ (sub_ne_zero.mpr hFG.ne')]; ring
              · rw [if_neg h1, if_neg h2])
        have hT : Continuous (fun q : U => close2AngT q.1.1) :=
          continuous_close2AngT.comp (continuous_fst.comp continuous_subtype_val)
        exact (hT.neg.add (((continuous_const.mul hT).mul (hs.sub hG)).div (hF.sub hG)
          fun q => sub_ne_zero.mpr (close2SG_lt_close2SF_of_pos q.2).ne')).continuousOn
      · exact (hfR.comp continuous_subtype_val).continuousOn.congr fun q hq => by
          have hq' : close2SFOfV1 q.1.1 ≤ q.1.2 := hq
          have hFG := close2SG_lt_close2SF_of_pos q.2
          change close2AngMap q.1.1 q.1.2 = fR q.1; unfold close2AngMap
          rw [if_neg (by linarith only [hq', hFG]), if_pos hq']
    exact hcont.continuousAt (hopen.mem_nhds hv_pos)
  · push Not at hv_pos
    rcases lt_or_eq_of_le hv_pos with hv_neg | hv_zero
    · -- On `{q | q.1 < 0}`, `s_G = s_F = close2SCrit` and `t = 0`: 2-piece gluing of `fL` and `fR`!
      have hopen : IsOpen {q : ℝ × ℝ | q.1 < 0} := isOpen_lt continuous_fst continuous_const
      have hcont : ContinuousOn (fun q : ℝ × ℝ => close2AngMap q.1 q.2) {q : ℝ × ℝ | q.1 < 0} := by
        let U := {q : ℝ × ℝ | q.1 < 0}
        rw [continuousOn_iff_continuous_domRestrict]
        let C1 : Set U := {q | q.1.2 ≤ close2SCrit}
        let C2 : Set U := {q | close2SCrit ≤ q.1.2}
        have hs : Continuous (fun q : U => q.1.2) := continuous_snd.comp continuous_subtype_val
        have hC1 : IsClosed C1 := isClosed_le hs continuous_const
        have hC2 : IsClosed C2 := isClosed_le continuous_const hs
        have hunion : C1 ∪ C2 = Set.univ := by
          ext q; simp only [C1, C2, mem_union, mem_setOf_eq, mem_univ, iff_true]; exact le_total _ _
        rw [← continuousOn_univ, ← hunion]
        refine ContinuousOn.union_of_isClosed ?_ ?_ hC1 hC2
        · exact (hfL.comp continuous_subtype_val).continuousOn.congr fun q hq => by
            have hq' : q.1.2 ≤ close2SCrit := hq
            change close2AngMap q.1.1 q.1.2 = fL q.1; unfold close2AngMap
            rw [if_pos (by rw [close2SGOfV1_nonpos q.2.le]; exact hq')]
        · exact (hfR.comp continuous_subtype_val).continuousOn.congr fun q hq => by
            have hq' : close2SCrit ≤ q.1.2 := hq
            change close2AngMap q.1.1 q.1.2 = fR q.1; unfold close2AngMap
            rw [close2SGOfV1_nonpos q.2.le, close2SFOfV1_nonpos q.2.le, close2AngT_eq_zero q.2.le]
            by_cases h1 : q.1.2 ≤ close2SCrit
            · have heq : q.1.2 = close2SCrit := le_antisymm h1 hq'
              rw [if_pos h1, heq]
              dsimp only [fR]; rw [close2SFOfV1_nonpos q.2.le, close2AngT_eq_zero q.2.le, heq,
                sub_self, mul_zero, zero_div, add_zero, sub_zero, one_mul,
                div_self (by linarith only [close2SCrit_bounds.1])]; ring
            · rw [if_neg h1, if_pos hq']
              dsimp only [fR]; rw [close2SFOfV1_nonpos q.2.le, close2AngT_eq_zero q.2.le]
      exact hcont.continuousAt (hopen.mem_nhds hv_neg)
    · -- `p.1 = 0`: 3 subcases `p.2 < close2SCrit`, `p.2 > close2SCrit`, `p.2 = close2SCrit` (squeeze!).
      rcases lt_trichotomy p.2 close2SCrit with hs_lt | hs_eq | hs_gt
      · have hopen : IsOpen {q : ℝ × ℝ | q.2 < close2SGOfV1 q.1} :=
          isOpen_lt continuous_snd (continuous_close2SGOfV1.comp continuous_fst)
        have hmem : p ∈ {q : ℝ × ℝ | q.2 < close2SGOfV1 q.1} := by
          change p.2 < close2SGOfV1 p.1; rw [hv_zero, close2SGOfV1_nonpos le_rfl]; exact hs_lt
        have hev : (fun q : ℝ × ℝ => close2AngMap q.1 q.2) =ᶠ[𝓝 p] fL :=
          Filter.mem_of_superset (hopen.mem_nhds hmem) fun q hq => by
            have hq' : q.2 < close2SGOfV1 q.1 := hq
            change close2AngMap q.1 q.2 = fL q
            unfold close2AngMap; rw [if_pos (le_of_lt hq')]
        exact hfL.continuousAt.congr hev.symm
      · -- Squeeze at `(0, close2SCrit)`!
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hp_val : close2AngMap p.1 p.2 = 0 := by
          unfold close2AngMap
          rw [hv_zero, hs_eq, close2SGOfV1_nonpos le_rfl, close2AngT_eq_zero le_rfl, if_pos le_rfl,
            sub_zero, one_mul, div_self (by linarith only [close2SCrit_bounds.1])]; ring
        have hfL0 : fL p = 0 := by
          dsimp only [fL]; rw [hv_zero, hs_eq, close2SGOfV1_nonpos le_rfl, close2AngT_eq_zero le_rfl,
            sub_zero, one_mul, div_self (by linarith only [close2SCrit_bounds.1])]; ring
        have hfR0 : fR p = 0 := by
          dsimp only [fR]; rw [hv_zero, hs_eq, close2SFOfV1_nonpos le_rfl, close2AngT_eq_zero le_rfl,
            sub_self, mul_zero, zero_div, add_zero]
        have hT0 : close2AngT p.1 = 0 := by rw [hv_zero, close2AngT_eq_zero le_rfl]
        obtain ⟨δ1, hδ1, hL⟩ := Metric.continuousAt_iff.mp hfL.continuousAt ε hε
        obtain ⟨δ2, hδ2, hR⟩ := Metric.continuousAt_iff.mp hfR.continuousAt ε hε
        let fT : ℝ × ℝ → ℝ := fun q => close2AngT q.1
        have hfT : Continuous fT := continuous_close2AngT.comp continuous_fst
        obtain ⟨δ3, hδ3, hT⟩ := Metric.continuousAt_iff.mp hfT.continuousAt ε hε
        refine ⟨min δ1 (min δ2 δ3), lt_min hδ1 (lt_min hδ2 hδ3), fun q hq => ?_⟩
        rw [hp_val, Real.dist_eq, sub_zero]
        have h1 : |fL q| < ε := by
          have := hL (lt_of_lt_of_le hq (min_le_left _ _))
          rwa [hfL0, Real.dist_eq, sub_zero] at this
        have h2 : |fR q| < ε := by
          have := hR (lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _)))
          rwa [hfR0, Real.dist_eq, sub_zero] at this
        have h3 : close2AngT q.1 < ε := by
          have := hT (lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _)))
          change dist (close2AngT q.1) (close2AngT p.1) < ε at this
          rw [hT0, Real.dist_eq, sub_zero, abs_of_nonneg (close2AngT_bounds q.1).1] at this
          exact this
        unfold close2AngMap
        split_ifs with c1 c2
        · exact h1
        · exact h2
        · have hFG : 0 < close2SFOfV1 q.1 - close2SGOfV1 q.1 := by linarith only [c1, c2]
          have hTnn := (close2AngT_bounds q.1).1
          have hq0 : 0 ≤ 2 * close2AngT q.1 * (q.2 - close2SGOfV1 q.1) / (close2SFOfV1 q.1 - close2SGOfV1 q.1) :=
            div_nonneg (mul_nonneg (by linarith only [hTnn]) (by linarith only [c1])) hFG.le
          have hq1 : 2 * close2AngT q.1 * (q.2 - close2SGOfV1 q.1) / (close2SFOfV1 q.1 - close2SGOfV1 q.1) ≤
              2 * close2AngT q.1 := (div_le_iff₀ hFG).mpr (by nlinarith only [c2, hTnn])
          rw [abs_lt]; constructor <;> linarith only [hq0, hq1, h3]
      · have hopen : IsOpen {q : ℝ × ℝ | close2SFOfV1 q.1 < q.2} :=
          isOpen_lt (continuous_close2SFOfV1.comp continuous_fst) continuous_snd
        have hmem : p ∈ {q : ℝ × ℝ | close2SFOfV1 q.1 < q.2} := by
          change close2SFOfV1 p.1 < p.2; rw [hv_zero, close2SFOfV1_nonpos le_rfl]; exact hs_gt
        have hev : (fun q : ℝ × ℝ => close2AngMap q.1 q.2) =ᶠ[𝓝 p] fR :=
          Filter.mem_of_superset (hopen.mem_nhds hmem) fun q hq => by
            have hq' : close2SFOfV1 q.1 < q.2 := hq
            have hGF := close2SG_le_close2SF_all q.1
            change close2AngMap q.1 q.2 = fR q
            unfold close2AngMap; rw [if_neg (by linarith only [hq', hGF]), if_pos (le_of_lt hq')]
        exact hfR.continuousAt.congr hev.symm

lemma continuous_close2AngInv : Continuous (fun p : ℝ × ℝ => close2AngInv p.1 p.2) := by
  let gL : ℝ × ℝ → ℝ := fun p => -1 + (close2SGOfV1 p.1 + 1) * (p.2 + 1) / (1 - close2AngT p.1)
  let gR : ℝ × ℝ → ℝ := fun p => close2SFOfV1 p.1 + (1 - close2SFOfV1 p.1) * (p.2 - close2AngT p.1) / (1 - close2AngT p.1)
  have hgL : Continuous gL :=
    continuous_const.add ((((continuous_close2SGOfV1.comp continuous_fst).add continuous_const).mul
      (continuous_snd.add continuous_const)).div
      (continuous_const.sub (continuous_close2AngT.comp continuous_fst))
      fun p => by linarith only [(close2AngT_bounds p.1).2])
  have hgR : Continuous gR :=
    (continuous_close2SFOfV1.comp continuous_fst).add
      (((continuous_const.sub (continuous_close2SFOfV1.comp continuous_fst)).mul
        (continuous_snd.sub (continuous_close2AngT.comp continuous_fst))).div
        (continuous_const.sub (continuous_close2AngT.comp continuous_fst))
        fun p => by linarith only [(close2AngT_bounds p.1).2])
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hv_pos : 0 < p.1
  · have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have hcont : ContinuousOn (fun q : ℝ × ℝ => close2AngInv q.1 q.2) {q : ℝ × ℝ | 0 < q.1} := by
      let U := {q : ℝ × ℝ | 0 < q.1}
      rw [continuousOn_iff_continuous_domRestrict]
      let C1 : Set U := {q | q.1.2 ≤ -close2AngT q.1.1}
      let C2 : Set U := {q | -close2AngT q.1.1 ≤ q.1.2 ∧ q.1.2 ≤ close2AngT q.1.1}
      let C3 : Set U := {q | close2AngT q.1.1 ≤ q.1.2}
      have hT : Continuous (fun q : U => close2AngT q.1.1) :=
        continuous_close2AngT.comp (continuous_fst.comp continuous_subtype_val)
      have hs : Continuous (fun q : U => q.1.2) := continuous_snd.comp continuous_subtype_val
      have hC1 : IsClosed C1 := isClosed_le hs hT.neg
      have hC2 : IsClosed C2 := (isClosed_le hT.neg hs).inter (isClosed_le hs hT)
      have hC3 : IsClosed C3 := isClosed_le hT hs
      have hunion : C1 ∪ (C2 ∪ C3) = Set.univ := by
        ext q; simp only [C1, C2, C3, mem_union, mem_setOf_eq, mem_univ, iff_true]
        by_cases h1 : q.1.2 ≤ -close2AngT q.1.1
        · exact Or.inl h1
        · by_cases h2 : q.1.2 ≤ close2AngT q.1.1
          · exact Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
          · exact Or.inr (Or.inr (le_of_not_ge h2))
      rw [← continuousOn_univ, ← hunion]
      have hTpos : ∀ q : U, 0 < close2AngT q.1.1 := fun q => by
        unfold close2AngT
        exact div_pos (lt_of_lt_of_le (lt_min (by norm_num) q.2) (le_max_right _ _)) (by norm_num)
      refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hC2 hC3) hC1 (hC2.union hC3)
      · exact (hgL.comp continuous_subtype_val).continuousOn.congr fun q hq => by
          have hq' : q.1.2 ≤ -close2AngT q.1.1 := hq
          change close2AngInv q.1.1 q.1.2 = gL q.1; unfold close2AngInv; rw [if_pos hq']
      · refine ContinuousOn.congr
          (f := fun q : U => close2SGOfV1 q.1.1 +
            (close2SFOfV1 q.1.1 - close2SGOfV1 q.1.1) * (q.1.2 + close2AngT q.1.1) / (2 * close2AngT q.1.1))
          ?_ (fun q hq => by
            have htp := hTpos q
            have hd : 1 - close2AngT q.1.1 ≠ 0 := by linarith only [(close2AngT_bounds q.1.1).2]
            have hq1 : -close2AngT q.1.1 ≤ q.1.2 := hq.1
            have hq2 : q.1.2 ≤ close2AngT q.1.1 := hq.2
            change close2AngInv q.1.1 q.1.2 = _; dsimp only; unfold close2AngInv
            by_cases h1 : q.1.2 ≤ -close2AngT q.1.1
            · have heq : q.1.2 = -close2AngT q.1.1 := le_antisymm h1 hq1
              rw [if_pos h1, heq, show -close2AngT q.1.1 + close2AngT q.1.1 = 0 by ring, mul_zero,
                zero_div, add_zero, show -close2AngT q.1.1 + 1 = 1 - close2AngT q.1.1 by ring,
                mul_div_cancel_right₀ _ hd]; ring
            · by_cases h2 : close2AngT q.1.1 ≤ q.1.2
              · have heq : q.1.2 = close2AngT q.1.1 := le_antisymm hq2 h2
                rw [if_neg h1, if_pos h2, heq, sub_self, mul_zero, zero_div, add_zero,
                  show close2AngT q.1.1 + close2AngT q.1.1 = 2 * close2AngT q.1.1 by ring,
                  mul_div_cancel_right₀ _ (by linarith only [htp])]; ring
              · rw [if_neg h1, if_neg h2])
        have hG : Continuous (fun q : U => close2SGOfV1 q.1.1) :=
          continuous_close2SGOfV1.comp (continuous_fst.comp continuous_subtype_val)
        have hF : Continuous (fun q : U => close2SFOfV1 q.1.1) :=
          continuous_close2SFOfV1.comp (continuous_fst.comp continuous_subtype_val)
        exact (hG.add (((hF.sub hG).mul (hs.add hT)).div ((continuous_const (y := (2 : ℝ))).mul hT)
          fun q => by change 2 * close2AngT q.1.1 ≠ 0; linarith only [hTpos q])).continuousOn
      · exact (hgR.comp continuous_subtype_val).continuousOn.congr fun q hq => by
          have hq' : close2AngT q.1.1 ≤ q.1.2 := hq
          have htp := hTpos q
          change close2AngInv q.1.1 q.1.2 = gR q.1; unfold close2AngInv
          rw [if_neg (by linarith only [hq', htp]), if_pos hq']
    exact hcont.continuousAt (hopen.mem_nhds hv_pos)
  · push Not at hv_pos
    rcases lt_or_eq_of_le hv_pos with hv_neg | hv_zero
    · have hopen : IsOpen {q : ℝ × ℝ | q.1 < 0} := isOpen_lt continuous_fst continuous_const
      have hcont : ContinuousOn (fun q : ℝ × ℝ => close2AngInv q.1 q.2) {q : ℝ × ℝ | q.1 < 0} := by
        let U := {q : ℝ × ℝ | q.1 < 0}
        rw [continuousOn_iff_continuous_domRestrict]
        let C1 : Set U := {q | q.1.2 ≤ 0}
        let C2 : Set U := {q | 0 ≤ q.1.2}
        have hs : Continuous (fun q : U => q.1.2) := continuous_snd.comp continuous_subtype_val
        have hC1 : IsClosed C1 := isClosed_le hs continuous_const
        have hC2 : IsClosed C2 := isClosed_le continuous_const hs
        have hunion : C1 ∪ C2 = Set.univ := by
          ext q; simp only [C1, C2, mem_union, mem_setOf_eq, mem_univ, iff_true]; exact le_total _ _
        rw [← continuousOn_univ, ← hunion]
        refine ContinuousOn.union_of_isClosed ?_ ?_ hC1 hC2
        · exact (hgL.comp continuous_subtype_val).continuousOn.congr fun q hq => by
            have hq' : q.1.2 ≤ 0 := hq
            change close2AngInv q.1.1 q.1.2 = gL q.1; unfold close2AngInv
            rw [close2AngT_eq_zero q.2.le, neg_zero, if_pos hq']
            dsimp only [gL]; rw [close2AngT_eq_zero q.2.le]
        · exact (hgR.comp continuous_subtype_val).continuousOn.congr fun q hq => by
            have hq' : 0 ≤ q.1.2 := hq
            change close2AngInv q.1.1 q.1.2 = gR q.1; unfold close2AngInv
            rw [close2AngT_eq_zero q.2.le, neg_zero, close2SGOfV1_nonpos q.2.le, close2SFOfV1_nonpos q.2.le]
            by_cases h1 : q.1.2 ≤ 0
            · have heq : q.1.2 = 0 := le_antisymm h1 hq'
              rw [if_pos h1, heq]
              dsimp only [gR]; rw [close2SFOfV1_nonpos q.2.le, close2AngT_eq_zero q.2.le, heq]; ring
            · rw [if_neg h1, if_pos hq']
              dsimp only [gR]; rw [close2SFOfV1_nonpos q.2.le, close2AngT_eq_zero q.2.le]
      exact hcont.continuousAt (hopen.mem_nhds hv_neg)
    · rcases lt_trichotomy p.2 0 with hs_lt | hs_eq | hs_gt
      · have hopen : IsOpen {q : ℝ × ℝ | q.2 < -close2AngT q.1} :=
          isOpen_lt continuous_snd (continuous_close2AngT.comp continuous_fst).neg
        have hmem : p ∈ {q : ℝ × ℝ | q.2 < -close2AngT q.1} := by
          change p.2 < -close2AngT p.1; rw [hv_zero, close2AngT_eq_zero le_rfl, neg_zero]; exact hs_lt
        have hev : (fun q : ℝ × ℝ => close2AngInv q.1 q.2) =ᶠ[𝓝 p] gL :=
          Filter.mem_of_superset (hopen.mem_nhds hmem) fun q hq => by
            have hq' : q.2 < -close2AngT q.1 := hq
            change close2AngInv q.1 q.2 = gL q
            unfold close2AngInv; rw [if_pos (le_of_lt hq')]
        exact hgL.continuousAt.congr hev.symm
      · -- Squeeze at `(0, 0)`!
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hp_val : close2AngInv p.1 p.2 = close2SCrit := by
          unfold close2AngInv
          rw [hv_zero, hs_eq, close2AngT_eq_zero le_rfl, neg_zero, if_pos le_rfl,
            close2SGOfV1_nonpos le_rfl]; ring
        have hgL0 : gL p = close2SCrit := by
          dsimp only [gL]; rw [hv_zero, hs_eq, close2AngT_eq_zero le_rfl, close2SGOfV1_nonpos le_rfl]; ring
        have hgR0 : gR p = close2SCrit := by
          dsimp only [gR]; rw [hv_zero, hs_eq, close2AngT_eq_zero le_rfl, close2SFOfV1_nonpos le_rfl]; ring
        have hG0 : close2SGOfV1 p.1 = close2SCrit := by rw [hv_zero, close2SGOfV1_nonpos le_rfl]
        have hF0 : close2SFOfV1 p.1 = close2SCrit := by rw [hv_zero, close2SFOfV1_nonpos le_rfl]
        obtain ⟨δ1, hδ1, hL⟩ := Metric.continuousAt_iff.mp hgL.continuousAt ε hε
        obtain ⟨δ2, hδ2, hR⟩ := Metric.continuousAt_iff.mp hgR.continuousAt ε hε
        let fG : ℝ × ℝ → ℝ := fun q => close2SGOfV1 q.1
        let fF : ℝ × ℝ → ℝ := fun q => close2SFOfV1 q.1
        have hfG : Continuous fG := continuous_close2SGOfV1.comp continuous_fst
        have hfF : Continuous fF := continuous_close2SFOfV1.comp continuous_fst
        obtain ⟨δ3, hδ3, hG⟩ := Metric.continuousAt_iff.mp hfG.continuousAt ε hε
        obtain ⟨δ4, hδ4, hF⟩ := Metric.continuousAt_iff.mp hfF.continuousAt ε hε
        refine ⟨min (min δ1 δ2) (min δ3 δ4), lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4), fun q hq => ?_⟩
        rw [hp_val, Real.dist_eq]
        have h1 : |gL q - close2SCrit| < ε := by
          have := hL (lt_of_lt_of_le hq ((min_le_left _ _).trans (min_le_left _ _)))
          rwa [hgL0, Real.dist_eq] at this
        have h2 : |gR q - close2SCrit| < ε := by
          have := hR (lt_of_lt_of_le hq ((min_le_left _ _).trans (min_le_right _ _)))
          rwa [hgR0, Real.dist_eq] at this
        have h3 : |close2SGOfV1 q.1 - close2SCrit| < ε := by
          have := hG (lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _)))
          change dist (close2SGOfV1 q.1) (close2SGOfV1 p.1) < ε at this
          rwa [hG0, Real.dist_eq] at this
        have h4 : |close2SFOfV1 q.1 - close2SCrit| < ε := by
          have := hF (lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _)))
          change dist (close2SFOfV1 q.1) (close2SFOfV1 p.1) < ε at this
          rwa [hF0, Real.dist_eq] at this
        unfold close2AngInv
        split_ifs with c1 c2
        · exact h1
        · exact h2
        · have htp : 0 < close2AngT q.1 := by linarith only [c1, c2]
          have hGF := close2SG_le_close2SF_all q.1
          have hq0 : 0 ≤ (close2SFOfV1 q.1 - close2SGOfV1 q.1) * (q.2 + close2AngT q.1) / (2 * close2AngT q.1) :=
            div_nonneg (mul_nonneg (by linarith only [hGF]) (by linarith only [c1])) (by linarith only [htp])
          have hq1 : (close2SFOfV1 q.1 - close2SGOfV1 q.1) * (q.2 + close2AngT q.1) / (2 * close2AngT q.1) ≤
              close2SFOfV1 q.1 - close2SGOfV1 q.1 :=
            (div_le_iff₀ (by linarith only [htp])).mpr (by nlinarith only [c2, hGF])
          rw [abs_lt]; constructor <;>
            linarith only [hq0, hq1, (abs_lt.mp h3).1, (abs_lt.mp h3).2, (abs_lt.mp h4).1, (abs_lt.mp h4).2]
      · have hopen : IsOpen {q : ℝ × ℝ | close2AngT q.1 < q.2} :=
          isOpen_lt (continuous_close2AngT.comp continuous_fst) continuous_snd
        have hmem : p ∈ {q : ℝ × ℝ | close2AngT q.1 < q.2} := by
          change close2AngT p.1 < p.2; rw [hv_zero, close2AngT_eq_zero le_rfl]; exact hs_gt
        have hev : (fun q : ℝ × ℝ => close2AngInv q.1 q.2) =ᶠ[𝓝 p] gR :=
          Filter.mem_of_superset (hopen.mem_nhds hmem) fun q hq => by
            have hq' : close2AngT q.1 < q.2 := hq
            have hTnn := (close2AngT_bounds q.1).1
            change close2AngInv q.1 q.2 = gR q
            unfold close2AngInv; rw [if_neg (by linarith only [hq', hTnn]), if_pos (le_of_lt hq')]
        exact hgR.continuousAt.congr hev.symm

/-- Lift any sign-preserving sine map `s ↦ s'` fixing `±1` to `BoundaryS1`. -/
private def close2CircleLift (f : ℝ → ℝ) (hf : ∀ s, -1 ≤ s → s ≤ 1 → -1 ≤ f s ∧ f s ≤ 1)
    (θ : BoundaryS1) : BoundaryS1 :=
  ⟨WithLp.toLp 2 ![if 0 ≤ θ.1 0 then Real.sqrt (1 - f (θ.1 1) ^ 2) else -Real.sqrt (1 - f (θ.1 1) ^ 2),
    f (θ.1 1)], by
    have hsq : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
      have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1
    have hs1 : -1 ≤ θ.1 1 ∧ θ.1 1 ≤ 1 := by
      have : (θ.1 1) ^ 2 ≤ 1 := by nlinarith only [hsq, sq_nonneg (θ.1 0)]
      rw [← sq_abs] at this
      exact abs_le.mp (by nlinarith only [this, abs_nonneg (θ.1 1)])
    have hfb := hf (θ.1 1) hs1.1 hs1.2
    have hnn : 0 ≤ 1 - f (θ.1 1) ^ 2 := by nlinarith only [hfb.1, hfb.2]
    rw [mem_sphere_zero_iff_norm]
    have hnorm_sq : ‖(WithLp.toLp 2 ![if 0 ≤ θ.1 0 then Real.sqrt (1 - f (θ.1 1) ^ 2) else -Real.sqrt (1 - f (θ.1 1) ^ 2),
        f (θ.1 1)] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs
      · rw [Real.sq_sqrt hnn]; ring
      · rw [neg_sq, Real.sq_sqrt hnn]; ring
    nlinarith only [hnorm_sq, norm_nonneg (WithLp.toLp 2 ![if 0 ≤ θ.1 0 then Real.sqrt (1 - f (θ.1 1) ^ 2) else -Real.sqrt (1 - f (θ.1 1) ^ 2), f (θ.1 1)] : Euc 2)]⟩

def close2CircleMap (v₁ : ℝ) (θ : BoundaryS1) : BoundaryS1 :=
  close2CircleLift (close2AngMap v₁) (fun _ h1 h2 => close2AngMap_bounds h1 h2) θ

def close2CircleInv (v₁ : ℝ) (θ : BoundaryS1) : BoundaryS1 :=
  close2CircleLift (close2AngInv v₁) (fun _ h1 h2 => close2AngInv_bounds h1 h2) θ

private lemma s1_sq_sum_close2 (θ : BoundaryS1) : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
  have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
  simpa only [Real.norm_eq_abs, sq_abs] using h1

lemma close2CircleInv_close2CircleMap (v₁ : ℝ) (θ : BoundaryS1) :
    close2CircleInv v₁ (close2CircleMap v₁ θ) = θ := by
  apply Subtype.ext; ext i; fin_cases i
  · change (if 0 ≤ (close2CircleMap v₁ θ).1 0
      then Real.sqrt (1 - close2AngInv v₁ ((close2CircleMap v₁ θ).1 1) ^ 2)
      else -Real.sqrt (1 - close2AngInv v₁ ((close2CircleMap v₁ θ).1 1) ^ 2)) = θ.1 0
    have h1 : (close2CircleMap v₁ θ).1 1 = close2AngMap v₁ (θ.1 1) := rfl
    rw [h1, close2AngInv_close2AngMap]
    have hsq := s1_sq_sum_close2 θ
    have h1sub : 1 - (θ.1 1) ^ 2 = (θ.1 0) ^ 2 := by linarith only [hsq]
    rw [h1sub, Real.sqrt_sq_eq_abs]
    have h0 : (close2CircleMap v₁ θ).1 0 =
        if 0 ≤ θ.1 0 then Real.sqrt (1 - close2AngMap v₁ (θ.1 1) ^ 2)
        else -Real.sqrt (1 - close2AngMap v₁ (θ.1 1) ^ 2) := rfl
    rw [h0]
    by_cases hc : 0 ≤ θ.1 0
    · rw [if_pos hc, if_pos (Real.sqrt_nonneg _), abs_of_nonneg hc]
    · push Not at hc
      have hne : Real.sqrt (1 - close2AngMap v₁ (θ.1 1) ^ 2) ≠ 0 := by
        intro h0'
        have hs1 : -1 ≤ θ.1 1 ∧ θ.1 1 ≤ 1 := by
          have : (θ.1 1) ^ 2 ≤ 1 := by nlinarith only [hsq, sq_nonneg (θ.1 0)]
          rw [← sq_abs] at this; exact abs_le.mp (by nlinarith only [this, abs_nonneg (θ.1 1)])
        have hfb := close2AngMap_bounds (v₁ := v₁) hs1.1 hs1.2
        have hsq' : 1 - close2AngMap v₁ (θ.1 1) ^ 2 = 0 := by
          have := congrArg (fun x => x ^ 2) h0'
          rw [Real.sq_sqrt (by nlinarith only [hfb.1, hfb.2]), zero_pow (by norm_num)] at this
          exact this
        have hpm : close2AngMap v₁ (θ.1 1) = 1 ∨ close2AngMap v₁ (θ.1 1) = -1 :=
          sq_eq_one_iff.mp (by linarith only [hsq'])
        have hθ1 : θ.1 1 = 1 ∨ θ.1 1 = -1 := by
          rcases hpm with h | h
          · left
            calc θ.1 1 = close2AngInv v₁ (close2AngMap v₁ (θ.1 1)) := (close2AngInv_close2AngMap v₁ _).symm
              _ = close2AngInv v₁ (close2AngMap v₁ 1) := by rw [h, close2AngMap_one]
              _ = 1 := close2AngInv_close2AngMap v₁ 1
          · right
            calc θ.1 1 = close2AngInv v₁ (close2AngMap v₁ (θ.1 1)) := (close2AngInv_close2AngMap v₁ _).symm
              _ = close2AngInv v₁ (close2AngMap v₁ (-1)) := by rw [h, close2AngMap_neg_one]
              _ = -1 := close2AngInv_close2AngMap v₁ (-1)
        rcases hθ1 with h | h <;> nlinarith only [h, hsq, hc]
      rw [if_neg (not_le.mpr hc), if_neg (not_le.mpr (neg_lt_zero.mpr (lt_of_le_of_ne (Real.sqrt_nonneg _) hne.symm))),
        abs_of_neg hc, neg_neg]
  · change close2AngInv v₁ (close2AngMap v₁ (θ.1 1)) = θ.1 1
    exact close2AngInv_close2AngMap v₁ (θ.1 1)

lemma close2CircleMap_close2CircleInv (v₁ : ℝ) (θ : BoundaryS1) :
    close2CircleMap v₁ (close2CircleInv v₁ θ) = θ := by
  apply Subtype.ext; ext i; fin_cases i
  · change (if 0 ≤ (close2CircleInv v₁ θ).1 0
      then Real.sqrt (1 - close2AngMap v₁ ((close2CircleInv v₁ θ).1 1) ^ 2)
      else -Real.sqrt (1 - close2AngMap v₁ ((close2CircleInv v₁ θ).1 1) ^ 2)) = θ.1 0
    have h1 : (close2CircleInv v₁ θ).1 1 = close2AngInv v₁ (θ.1 1) := rfl
    rw [h1, close2AngMap_close2AngInv]
    have hsq := s1_sq_sum_close2 θ
    have h1sub : 1 - (θ.1 1) ^ 2 = (θ.1 0) ^ 2 := by linarith only [hsq]
    rw [h1sub, Real.sqrt_sq_eq_abs]
    have h0 : (close2CircleInv v₁ θ).1 0 =
        if 0 ≤ θ.1 0 then Real.sqrt (1 - close2AngInv v₁ (θ.1 1) ^ 2)
        else -Real.sqrt (1 - close2AngInv v₁ (θ.1 1) ^ 2) := rfl
    rw [h0]
    by_cases hc : 0 ≤ θ.1 0
    · rw [if_pos hc, if_pos (Real.sqrt_nonneg _), abs_of_nonneg hc]
    · push Not at hc
      have hne : Real.sqrt (1 - close2AngInv v₁ (θ.1 1) ^ 2) ≠ 0 := by
        intro h0'
        have hs1 : -1 ≤ θ.1 1 ∧ θ.1 1 ≤ 1 := by
          have : (θ.1 1) ^ 2 ≤ 1 := by nlinarith only [hsq, sq_nonneg (θ.1 0)]
          rw [← sq_abs] at this; exact abs_le.mp (by nlinarith only [this, abs_nonneg (θ.1 1)])
        have hfb := close2AngInv_bounds (v₁ := v₁) hs1.1 hs1.2
        have hsq' : 1 - close2AngInv v₁ (θ.1 1) ^ 2 = 0 := by
          have := congrArg (fun x => x ^ 2) h0'
          rw [Real.sq_sqrt (by nlinarith only [hfb.1, hfb.2]), zero_pow (by norm_num)] at this
          exact this
        have hpm : close2AngInv v₁ (θ.1 1) = 1 ∨ close2AngInv v₁ (θ.1 1) = -1 :=
          sq_eq_one_iff.mp (by linarith only [hsq'])
        have hθ1 : θ.1 1 = 1 ∨ θ.1 1 = -1 := by
          rcases hpm with h | h
          · left; rw [← close2AngMap_close2AngInv v₁ (θ.1 1), h, close2AngMap_one]
          · right; rw [← close2AngMap_close2AngInv v₁ (θ.1 1), h, close2AngMap_neg_one]
        rcases hθ1 with h | h <;> nlinarith only [h, hsq, hc]
      rw [if_neg (not_le.mpr hc), if_neg (not_le.mpr (neg_lt_zero.mpr (lt_of_le_of_ne (Real.sqrt_nonneg _) hne.symm))),
        abs_of_neg hc, neg_neg]
  · change close2AngMap v₁ (close2AngInv v₁ (θ.1 1)) = θ.1 1
    exact close2AngMap_close2AngInv v₁ (θ.1 1)

private lemma continuous_close2CircleLift {F : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hFb : ∀ v s, -1 ≤ s → s ≤ 1 → -1 ≤ F v s ∧ F v s ≤ 1)
    (hF1 : ∀ v, F v 1 = 1) (hFn1 : ∀ v, F v (-1) = -1) :
    Continuous (fun p : ℝ × BoundaryS1 => close2CircleLift (F p.1) (hFb p.1) p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · -- Coordinate 0: glue closed halves `{0 ≤ θ.1 0}` and `{θ.1 0 ≤ 0}`!
    let C1 : Set (ℝ × BoundaryS1) := {p | 0 ≤ p.2.1 0}
    let C2 : Set (ℝ × BoundaryS1) := {p | p.2.1 0 ≤ 0}
    have hc0 : Continuous (fun p : ℝ × BoundaryS1 => p.2.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    have hc1 : Continuous (fun p : ℝ × BoundaryS1 => p.2.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    have hC1 : IsClosed C1 := isClosed_le continuous_const hc0
    have hC2 : IsClosed C2 := isClosed_le hc0 continuous_const
    have hrt : Continuous (fun p : ℝ × BoundaryS1 => Real.sqrt (1 - F p.1 (p.2.1 1) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub ((hF.comp (continuous_fst.prodMk hc1)).pow 2))
    have hunion : C1 ∪ C2 = Set.univ := by
      ext p; simp only [C1, C2, mem_union, mem_setOf_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC1 hC2
    · exact hrt.continuousOn.congr fun p hp => by
        have hp' : 0 ≤ p.2.1 0 := hp
        change (if 0 ≤ p.2.1 0 then _ else _) = _; rw [if_pos hp']
    · exact hrt.neg.continuousOn.congr fun p hp => by
        have hp' : p.2.1 0 ≤ 0 := hp
        change (if 0 ≤ p.2.1 0 then _ else _) = -Real.sqrt (1 - F p.1 (p.2.1 1) ^ 2)
        by_cases h0 : 0 ≤ p.2.1 0
        · have heq : p.2.1 0 = 0 := le_antisymm hp' h0
          have hsq := s1_sq_sum_close2 p.2
          rw [heq, zero_pow (by norm_num), zero_add] at hsq
          have hpm : p.2.1 1 = 1 ∨ p.2.1 1 = -1 := sq_eq_one_iff.mp hsq
          rw [if_pos h0]
          rcases hpm with h | h
          · rw [h, hF1]; norm_num
          · rw [h, hFn1]; norm_num
        · rw [if_neg h0]
  · have hc1 : Continuous (fun p : ℝ × BoundaryS1 => p.2.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    exact hF.comp (continuous_fst.prodMk hc1)

lemma continuous_close2CircleMap : Continuous (fun p : ℝ × BoundaryS1 => close2CircleMap p.1 p.2) :=
  continuous_close2CircleLift continuous_close2AngMap
    (fun _ _ h1 h2 => close2AngMap_bounds h1 h2) close2AngMap_one close2AngMap_neg_one

lemma continuous_close2CircleInv : Continuous (fun p : ℝ × BoundaryS1 => close2CircleInv p.1 p.2) :=
  continuous_close2CircleLift continuous_close2AngInv
    (fun _ _ h1 h2 => close2AngInv_bounds h1 h2)
    (fun v => by conv_lhs => rw [← close2AngMap_one v]; exact close2AngInv_close2AngMap v 1)
    (fun v => by conv_lhs => rw [← close2AngMap_neg_one v]; exact close2AngInv_close2AngMap v (-1))

end AngularMap

/-! ## Section 6: Step A (`boostAnnulusOpen (1/8) ≃ₜ close2StraightAnnulusOpen`) & Step B (`≃ₜ a4CubeOpen (1 + 1/8)`) -/

section CompositeExcisionHomeo

/-- Open straight-space annular domain `{15/136 < ‖w‖ < 165/16, ‖v‖ < 9/8}` in `Euc 2 × Euc 2`. -/
def close2StraightAnnulusOpen : Set (Euc 2 × Euc 2) :=
  {p | 15 / 136 < ‖p.1‖ ∧ ‖p.1‖ < 165 / 16 ∧ ‖p.2‖ < 9 / 8}

/-- Decoupling map `x ↦ (w, v)` where `w = (close2ToStraightW x 1, close2ToStraightW x 2)` and
`v = (euc4ToEuc2Prod x).2`. -/
def close2Decouple (x : Euc4) : Euc 2 × Euc 2 :=
  (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2], (euc4ToEuc2Prod x).2)

lemma continuous_close2Decouple : Continuous close2Decouple := by
  unfold close2Decouple
  have hw : Continuous (fun x : Euc4 => (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.comp contDiff_close2ToStraightW.continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.comp contDiff_close2ToStraightW.continuous)
  exact hw.prodMk (continuous_snd.comp continuous_euc4ToEuc2Prod)

lemma injective_close2Decouple : Function.Injective close2Decouple := by
  intro x₁ x₂ hEq
  have hw := congrArg Prod.fst hEq
  have hv := congrArg Prod.snd hEq
  change (euc4ToEuc2Prod x₁).2 = (euc4ToEuc2Prod x₂).2 at hv
  have h1 : close2ToStraightW x₁ 1 = close2ToStraightW x₂ 1 := congrArg (fun p : Euc 2 => p 0) hw
  have h2 : close2ToStraightW x₁ 2 = close2ToStraightW x₂ 2 := congrArg (fun p : Euc 2 => p 1) hw
  have h0 : close2ToStraightW x₁ 0 = close2ToStraightW x₂ 0 := by
    change close2RadV close2EtaH (euc4ToEuc2Prod x₁).2 0 = close2RadV close2EtaH (euc4ToEuc2Prod x₂).2 0
    rw [hv]
  have h3 : close2ToStraightW x₁ 3 = close2ToStraightW x₂ 3 := by
    change close2RadV close2EtaH (euc4ToEuc2Prod x₁).2 1 = close2RadV close2EtaH (euc4ToEuc2Prod x₂).2 1
    rw [hv]
  exact injective_close2ToStraightW (euc4_ext h0 h1 h2 h3)

private lemma norm_close2RadU_15_32_iff {u : Euc 2} :
    15 / 136 < ‖close2RadU u‖ ↔ 15 / 32 < ‖u‖ := by
  have hf : close2RadUFactor ((15 / 32 : ℝ) ^ 2) = 4 / 17 := by
    rw [close2RadUFactor_eq_exact (by norm_num) (by unfold close2RadUA; norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15 / 32)]
    norm_num
  constructor
  · intro hgt
    by_contra hle; push Not at hle
    have hmono := monotone_close2RadUFactor (show ‖u‖ ^ 2 ≤ (15 / 32 : ℝ) ^ 2 by nlinarith only [hle, norm_nonneg u])
    rw [norm_close2RadU_eq] at hgt
    nlinarith only [hgt, hmono, hf, hle, norm_nonneg u, (close2RadUFactor_pos_le (‖u‖ ^ 2)).1]
  · intro hgt
    have hmono := monotone_close2RadUFactor (show (15 / 32 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 by nlinarith only [hgt])
    rw [norm_close2RadU_eq]
    nlinarith only [hgt, hmono, hf]

private lemma norm_close2RadU_33_32_iff {u : Euc 2} :
    ‖close2RadU u‖ < 165 / 16 ↔ ‖u‖ < 33 / 32 := by
  constructor
  · intro hlt
    by_contra hge; push Not at hge
    rw [close2RadU_eq_ten (by linarith only [hge]), norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hlt
    linarith only [hlt, hge]
  · intro hlt
    rcases le_or_gt 1 ‖u‖ with hu1 | hu1
    · rw [close2RadU_eq_ten hu1, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      linarith only [hlt]
    · have h10 := norm_close2RadU_le_iff_one.mpr hu1.le
      linarith only [h10]

private lemma norm_close2Decouple_shell_iff {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hr1' : r₁ ≤ 1 / 5)
    (hr2 : 9 ≤ r₂) (x : Euc4) :
    (r₁ ≤ ‖(close2Decouple x).1‖ ∧ ‖(close2Decouple x).1‖ ≤ r₂) ↔
      (r₁ ≤ ‖close2RadU (euc4ToEuc2Prod x).1‖ ∧ ‖close2RadU (euc4ToEuc2Prod x).1‖ ≤ r₂) := by
  have hsh := close2Straighten_maps_shell close2EtaH_pos (by linarith only [close2EtaH_le_const])
    hr1 hr1' hr2
    (mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
      (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
      (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1))
  have hw_sq : ‖(close2Decouple x).1‖ ^ 2 = close2ToStraightW x 1 ^ 2 + close2ToStraightW x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [close2Decouple, Real.norm_eq_abs, sq_abs]
  have hy_sq : ‖close2RadU (euc4ToEuc2Prod x).1‖ ^ 2 =
      close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have h1 : (mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
      (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
      (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1)) 1 = close2RadU (euc4ToEuc2Prod x).1 0 := rfl
  have h2 : (mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
      (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
      (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1)) 2 = close2RadU (euc4ToEuc2Prod x).1 1 := rfl
  rw [h1, h2, ← hy_sq] at hsh
  have hsh' : (r₁ ^ 2 ≤ ‖(close2Decouple x).1‖ ^ 2 ∧ ‖(close2Decouple x).1‖ ^ 2 ≤ r₂ ^ 2) ↔
      (r₁ ^ 2 ≤ ‖close2RadU (euc4ToEuc2Prod x).1‖ ^ 2 ∧ ‖close2RadU (euc4ToEuc2Prod x).1‖ ^ 2 ≤ r₂ ^ 2) := by
    simpa [hw_sq, close2ToStraightW] using hsh
  have hnn1 : 0 ≤ ‖(close2Decouple x).1‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖close2RadU (euc4ToEuc2Prod x).1‖ := norm_nonneg _
  have hr2p : 0 ≤ r₂ := by linarith only [hr2]
  constructor
  · rintro ⟨a, b⟩
    have ⟨c, d⟩ := hsh'.mp ⟨by nlinarith only [a, hr1, hnn1], by nlinarith only [b, hnn1, hr2p]⟩
    exact ⟨by nlinarith only [c, hr1, hnn2], by nlinarith only [d, hnn2, hr2p]⟩
  · rintro ⟨a, b⟩
    have ⟨c, d⟩ := hsh'.mpr ⟨by nlinarith only [a, hr1, hnn2], by nlinarith only [b, hnn2, hr2p]⟩
    exact ⟨by nlinarith only [c, hr1, hnn1], by nlinarith only [d, hnn1, hr2p]⟩

private lemma close2Decouple_mem_open_iff (x : Euc4) :
    close2Decouple x ∈ close2StraightAnnulusOpen ↔ x ∈ boostAnnulusOpen (1 / 8) := by
  have hlo : 15 / 136 < ‖(close2Decouple x).1‖ ↔ 15 / 136 < ‖close2RadU (euc4ToEuc2Prod x).1‖ := by
    constructor
    · intro hgt
      by_contra hle; push Not at hle
      have hfix' : close2ToStraightW x = mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
          (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
          (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1) := by
        refine close2Straighten_eq_self_of_norm_le ?_
        have hy_sq : close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 =
            ‖close2RadU (euc4ToEuc2Prod x).1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h1 : (mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
            (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
            (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1)) 1 = close2RadU (euc4ToEuc2Prod x).1 0 := rfl
        have h2 : (mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
            (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
            (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1)) 2 = close2RadU (euc4ToEuc2Prod x).1 1 := rfl
        rw [h1, h2, hy_sq]; nlinarith only [hle, norm_nonneg (close2RadU (euc4ToEuc2Prod x).1)]
      have hw_eq : (close2Decouple x).1 = close2RadU (euc4ToEuc2Prod x).1 := by
        ext i; fin_cases i <;> simp [close2Decouple, hfix']
      rw [hw_eq] at hgt; linarith only [hgt, hle]
    · intro hgt
      set r' := min (1 / 5 : ℝ) ((15 / 136 + ‖close2RadU (euc4ToEuc2Prod x).1‖) / 2)
      have hr'_gt : 15 / 136 < r' := lt_min (by norm_num) (by linarith only [hgt])
      have hr'_le : r' ≤ ‖close2RadU (euc4ToEuc2Prod x).1‖ := (min_le_right _ _).trans (by linarith only [hgt])
      have hsh := norm_close2Decouple_shell_iff (r₁ := r') (r₂ := max 9 (‖close2RadU (euc4ToEuc2Prod x).1‖ + 1))
        (by linarith only [hr'_gt]) (min_le_left _ _) (le_max_left _ _) x
      have hge := (hsh.mpr ⟨hr'_le, le_trans (by linarith) (le_max_right _ _)⟩).1
      linarith only [hge, hr'_gt]
  have hhi : ‖(close2Decouple x).1‖ < 165 / 16 ↔ ‖close2RadU (euc4ToEuc2Prod x).1‖ < 165 / 16 := by
    constructor
    · intro hlt
      by_contra hge; push Not at hge
      have hfix' : close2ToStraightW x = mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
          (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
          (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1) := by
        refine close2Straighten_eq_self_of_norm_ge ?_
        have hy_sq : close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 =
            ‖close2RadU (euc4ToEuc2Prod x).1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h1 : (mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
            (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
            (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1)) 1 = close2RadU (euc4ToEuc2Prod x).1 0 := rfl
        have h2 : (mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
            (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
            (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1)) 2 = close2RadU (euc4ToEuc2Prod x).1 1 := rfl
        rw [h1, h2, hy_sq]; nlinarith only [hge]
      have hw_eq : (close2Decouple x).1 = close2RadU (euc4ToEuc2Prod x).1 := by
        ext i; fin_cases i <;> simp [close2Decouple, hfix']
      rw [hw_eq] at hlt; linarith only [hlt, hge]
    · intro hlt
      set r' := max 9 ((‖close2RadU (euc4ToEuc2Prod x).1‖ + 165 / 16) / 2)
      have hr'_lt : r' < 165 / 16 := max_lt (by norm_num) (by linarith only [hlt])
      have hr'_ge : ‖close2RadU (euc4ToEuc2Prod x).1‖ ≤ r' :=
        (show ‖close2RadU (euc4ToEuc2Prod x).1‖ ≤ (‖close2RadU (euc4ToEuc2Prod x).1‖ + 165 / 16) / 2 by
          linarith only [hlt]).trans (le_max_right _ _)
      have hsh := norm_close2Decouple_shell_iff (r₁ := 0) (r₂ := r')
        (by norm_num) (by norm_num) (le_max_left _ _) x
      have hle := (hsh.mpr ⟨norm_nonneg _, hr'_ge⟩).2
      linarith only [hle, hr'_lt]
  change (15 / 136 < ‖(close2Decouple x).1‖ ∧ ‖(close2Decouple x).1‖ < 165 / 16 ∧ ‖(euc4ToEuc2Prod x).2‖ < 9 / 8) ↔
    (1 / 2 - (1 / 8) / 4 < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 1 + (1 / 8) / 4 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1 + 1 / 8)
  rw [show (1 / 2 : ℝ) - (1 / 8) / 4 = 15 / 32 by norm_num,
    show (1 : ℝ) + (1 / 8) / 4 = 33 / 32 by norm_num,
    show (1 : ℝ) + 1 / 8 = 9 / 8 by norm_num]
  rw [hlo, hhi, norm_close2RadU_15_32_iff, norm_close2RadU_33_32_iff]

private lemma close2Decouple_mem_box_iff (x : Euc4) :
    (1 / 8 ≤ ‖(close2Decouple x).1‖ ∧ ‖(close2Decouple x).1‖ ≤ 10 ∧ ‖(close2Decouple x).2‖ ≤ 1) ↔
      x ∈ boostAnnulusBox := by
  have hsh := norm_close2Decouple_shell_iff (r₁ := 1 / 8) (r₂ := 10) (by norm_num) (by norm_num) (by norm_num) x
  change (1 / 8 ≤ ‖(close2Decouple x).1‖ ∧ ‖(close2Decouple x).1‖ ≤ 10 ∧ ‖(euc4ToEuc2Prod x).2‖ ≤ 1) ↔
    (1 / 2 ≤ ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod x).2‖ ≤ 1)
  rw [← and_assoc, hsh, norm_close2RadU_ge_iff_half, norm_close2RadU_le_iff_one, and_assoc]

private lemma surjective_close2RadU : Function.Surjective close2RadU := by
  intro y
  by_cases hy : y = 0
  · subst hy; exact ⟨0, by simp [close2RadU]⟩
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let φ : ℝ → ℝ := fun r => r * close2RadUFactor (r ^ 2)
    have hφ_cont : Continuous φ :=
      continuous_id.mul (contDiff_close2RadUFactor.continuous.comp (continuous_id.pow 2))
    let M : ℝ := max 1 (‖y‖ / 10 + 1)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφM : ‖y‖ ≤ φ M := by
      dsimp only [φ]
      have hsq : close2RadUB ≤ M ^ 2 := by have := close2RadU_ab_bounds.2.2.1; nlinarith only [hM1, this]
      rw [close2RadUFactor_eq_ten hsq]
      have : ‖y‖ / 10 + 1 ≤ M := le_max_right _ _
      linarith only [this]
    obtain ⟨r, hr, hφr⟩ := intermediate_value_Icc (by linarith only [hM1] : (0 : ℝ) ≤ M)
      hφ_cont.continuousOn ⟨hφ0.symm ▸ hy_pos.le, hφM⟩
    have hr_pos : 0 < r := by
      rcases eq_or_lt_of_le hr.1 with rfl | hpos
      · rw [hφ0] at hφr; linarith only [hφr, hy_pos]
      · exact hpos
    refine ⟨(r / ‖y‖) • y, ?_⟩
    have hnu : ‖(r / ‖y‖) • y‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hy_pos), div_mul_cancel₀ _ hy_pos.ne']
    unfold close2RadU
    rw [hnu, smul_smul, mul_div_assoc', mul_comm (close2RadUFactor (r ^ 2)) r]
    change (φ r / ‖y‖) • y = y
    rw [hφr, div_self hy_pos.ne', one_smul]

private lemma surjective_close2Decouple : Function.Surjective close2Decouple := by
  intro ⟨w, v⟩
  set vr := close2RadV close2EtaH v
  obtain ⟨y, hy⟩ := surjective_close2Straighten close2EtaH_pos (by linarith only [close2EtaH_le_const])
    (mkEuc4 (vr 0) (w 0) (w 1) (vr 1))
  obtain ⟨u, hu⟩ := surjective_close2RadU (WithLp.toLp 2 ![y 1, y 2])
  have hy0 : y 0 = vr 0 := by simpa [close2Straighten] using congrArg (fun p : Euc4 => p 0) hy
  have hy3 : y 3 = vr 1 := by simpa [close2Straighten] using congrArg (fun p : Euc4 => p 3) hy
  have hu0 : close2RadU u 0 = y 1 := by simpa using congrArg (fun p : Euc 2 => p 0) hu
  have hu1 : close2RadU u 1 = y 2 := by simpa using congrArg (fun p : Euc 2 => p 1) hu
  have hy_eq : mkEuc4 (close2RadV close2EtaH v 0) (close2RadU u 0) (close2RadU u 1)
      (close2RadV close2EtaH v 1) = y := euc4_ext hy0.symm hu0 hu1 hy3.symm
  refine ⟨euc2ProdToEuc4 (u, v), ?_⟩
  apply Prod.ext
  · ext i; fin_cases i
    · change close2ToStraightW (euc2ProdToEuc4 (u, v)) 1 = w 0
      unfold close2ToStraightW; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_eq, hy]; rfl
    · change close2ToStraightW (euc2ProdToEuc4 (u, v)) 2 = w 1
      unfold close2ToStraightW; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_eq, hy]; rfl
  · change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2 = v
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private def close2Ksrc : Set Euc4 :=
  {x | ‖(euc4ToEuc2Prod x).1‖ ≤ 2 ∧ ‖(euc4ToEuc2Prod x).2‖ ≤ 2}

private def close2Ktgt : Set (Euc 2 × Euc 2) :=
  {p | ‖p.1‖ ≤ 20 ∧ ‖p.2‖ ≤ 2}

private lemma close2Decouple_mem_Ktgt_iff (x : Euc4) :
    close2Decouple x ∈ close2Ktgt ↔ x ∈ close2Ksrc := by
  have hsh := norm_close2Decouple_shell_iff (r₁ := 0) (r₂ := 20) (by norm_num) (by norm_num) (by norm_num) x
  have h20 : ‖close2RadU (euc4ToEuc2Prod x).1‖ ≤ 20 ↔ ‖(euc4ToEuc2Prod x).1‖ ≤ 2 := by
    constructor
    · intro h
      by_contra hgt; push Not at hgt
      rw [close2RadU_eq_ten (by linarith only [hgt]), norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h
      linarith only [h, hgt]
    · intro h
      rcases le_or_gt 1 ‖(euc4ToEuc2Prod x).1‖ with hu1 | hu1
      · rw [close2RadU_eq_ten hu1, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        linarith only [h]
      · exact (norm_close2RadU_le_iff_one.mpr hu1.le).trans (by norm_num)
  change (‖(close2Decouple x).1‖ ≤ 20 ∧ ‖(euc4ToEuc2Prod x).2‖ ≤ 2) ↔
    (‖(euc4ToEuc2Prod x).1‖ ≤ 2 ∧ ‖(euc4ToEuc2Prod x).2‖ ≤ 2)
  have hiff : ‖(close2Decouple x).1‖ ≤ 20 ↔ ‖close2RadU (euc4ToEuc2Prod x).1‖ ≤ 20 := by
    constructor
    · intro h; exact (hsh.mp ⟨norm_nonneg _, h⟩).2
    · intro h; exact (hsh.mpr ⟨norm_nonneg _, h⟩).2
  rw [hiff, h20]

private def close2KHomeo : close2Ksrc ≃ₜ close2Ktgt := by
  have hKsrc_cpt : IsCompact close2Ksrc := by
    have hEq : close2Ksrc = euc2ProdToEuc4 ''
        (Metric.closedBall (0 : Euc 2) 2 ×ˢ Metric.closedBall (0 : Euc 2) 2) := by
      ext x; constructor
      · rintro ⟨h1, h2⟩
        exact ⟨euc4ToEuc2Prod x, ⟨mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr h2⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod x⟩
      · rintro ⟨⟨u, v⟩, ⟨h1, h2⟩, rfl⟩
        rw [mem_closedBall_zero_iff] at h1 h2
        exact ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact h1,
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact h2⟩
    rw [hEq]
    exact ((isCompact_closedBall (0 : Euc 2) 2).prod (isCompact_closedBall (0 : Euc 2) 2)).image
      continuous_euc2ProdToEuc4
  haveI : CompactSpace close2Ksrc := isCompact_iff_compactSpace.mp hKsrc_cpt
  let eK : close2Ksrc ≃ close2Ktgt :=
    Equiv.ofBijective (fun x => ⟨close2Decouple x.1, (close2Decouple_mem_Ktgt_iff x.1).mpr x.2⟩)
      ⟨fun a b hab => Subtype.ext (injective_close2Decouple (congrArg Subtype.val hab)),
       fun y => by
         obtain ⟨x, hx⟩ := surjective_close2Decouple y.1
         exact ⟨⟨x, (close2Decouple_mem_Ktgt_iff x).mp (hx ▸ y.2)⟩, Subtype.ext hx⟩⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := eK)
    (Continuous.subtype_mk (continuous_close2Decouple.comp continuous_subtype_val) _)

private lemma close2KHomeo_val (x : close2Ksrc) : (close2KHomeo x).1 = close2Decouple x.1 := rfl

/-- Step A: Homeomorphism `boostAnnulusOpen (1 / 8) ≃ₜ close2StraightAnnulusOpen`. -/
def close2AnnulusToStraightAnnulus : boostAnnulusOpen (1 / 8) ≃ₜ close2StraightAnnulusOpen where
  toFun := fun x => ⟨close2Decouple x.1, (close2Decouple_mem_open_iff x.1).mpr x.2⟩
  invFun := fun y =>
    ⟨(close2KHomeo.symm ⟨y.1, ⟨by linarith only [y.2.2.1], by linarith only [y.2.2.2]⟩⟩).1, by
      have hEq : close2Decouple
          (close2KHomeo.symm ⟨y.1, ⟨by linarith only [y.2.2.1], by linarith only [y.2.2.2]⟩⟩).1 = y.1 :=
        congrArg Subtype.val (close2KHomeo.apply_symm_apply
          ⟨y.1, ⟨by linarith only [y.2.2.1], by linarith only [y.2.2.2]⟩⟩)
      exact (close2Decouple_mem_open_iff _).mp (by rw [hEq]; exact y.2)⟩
  left_inv := fun x => Subtype.ext (by
    have hxK : x.1 ∈ close2Ksrc := ⟨by linarith only [x.2.2.1], by linarith only [x.2.2.2]⟩
    have hEq := congrArg Subtype.val (close2KHomeo.symm_apply_apply ⟨x.1, hxK⟩)
    exact hEq)
  right_inv := fun y => Subtype.ext (by
    have hyK : y.1 ∈ close2Ktgt := ⟨by linarith only [y.2.2.1], by linarith only [y.2.2.2]⟩
    change (close2KHomeo (close2KHomeo.symm ⟨y.1, hyK⟩)).1 = y.1
    exact congrArg Subtype.val (close2KHomeo.apply_symm_apply ⟨y.1, hyK⟩))
  continuous_toFun := continuous_induced_rng.mpr (continuous_close2Decouple.comp continuous_subtype_val)
  continuous_invFun := by
    have hinj : Continuous (fun y : close2StraightAnnulusOpen =>
        (⟨y.1, ⟨by linarith only [y.2.2.1], by linarith only [y.2.2.2]⟩⟩ : close2Ktgt)) :=
      continuous_induced_rng.mpr continuous_subtype_val
    have hval : Continuous (fun y : close2StraightAnnulusOpen =>
        (close2KHomeo.symm ⟨y.1, ⟨by linarith only [y.2.2.1], by linarith only [y.2.2.2]⟩⟩).1) :=
      continuous_subtype_val.comp (close2KHomeo.symm.continuous.comp hinj)
    exact continuous_induced_rng.mpr hval

private def close2UnitS1 (p : close2StraightAnnulusOpen) : BoundaryS1 :=
  ⟨‖p.1.1‖⁻¹ • p.1.1, by
    have hr_pos : 0 < ‖p.1.1‖ := lt_trans (by norm_num) p.2.1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
      inv_mul_cancel₀ hr_pos.ne']⟩

private lemma continuous_close2UnitS1 : Continuous close2UnitS1 := by
  have hw : Continuous (fun p : close2StraightAnnulusOpen => p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hnw_ne : ∀ p : close2StraightAnnulusOpen, ‖p.1.1‖ ≠ 0 := fun p =>
    (lt_trans (by norm_num : (0 : ℝ) < 15 / 136) p.2.1).ne'
  exact Continuous.subtype_mk ((hw.norm.inv₀ hnw_ne).smul hw) _

private def close2StraightToCubeFun (p : close2StraightAnnulusOpen) : BoundaryS1 × Euc 3 :=
  let r := ‖p.1.1‖
  let θ := close2UnitS1 p
  let v₁ := close2V1OfRS r (θ.1 1)
  let u2 := boostD2Square p.1.2
  (close2CircleMap v₁ θ, WithLp.toLp 2 ![u2 0, v₁, u2 1])

private def close2CubeToStraightFun (q : a4CubeOpen (1 + 1 / 8)) : Euc 2 × Euc 2 :=
  let v₁ := q.1.2 1
  let θ := close2CircleInv v₁ q.1.1
  let r := close2ROfV1S v₁ (θ.1 1)
  let z : Euc 2 := WithLp.toLp 2 ![q.1.2 0, q.1.2 2]
  (r • θ.1, boostD2Square.symm z)

private lemma continuous_close2StraightToCubeFun : Continuous close2StraightToCubeFun := by
  let v₁ : close2StraightAnnulusOpen → ℝ := fun p => close2V1OfRS ‖p.1.1‖ ((close2UnitS1 p).1 1)
  have hw : Continuous (fun p : close2StraightAnnulusOpen => p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hv : Continuous (fun p : close2StraightAnnulusOpen => p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hθ : Continuous (fun p : close2StraightAnnulusOpen => close2UnitS1 p) := continuous_close2UnitS1
  have hs : Continuous (fun p : close2StraightAnnulusOpen => (close2UnitS1 p).1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp hθ)
  have hv1 : Continuous v₁ :=
    continuousOn_close2V1OfRS.comp_continuous (hw.norm.prodMk hs) fun p => by
      refine ⟨trivial, ?_⟩
      have hsq := s1_sq_sum_close2 (close2UnitS1 p)
      have : ((close2UnitS1 p).1 1) ^ 2 ≤ 1 := by
        nlinarith only [hsq, sq_nonneg ((close2UnitS1 p).1 0)]
      rw [← sq_abs] at this
      exact abs_le.mp (by nlinarith only [this, abs_nonneg ((close2UnitS1 p).1 1)])
  have hpair : Continuous (fun p : close2StraightAnnulusOpen => (v₁ p, close2UnitS1 p)) :=
    hv1.prodMk hθ
  have hcircle : Continuous (fun p : close2StraightAnnulusOpen => close2CircleMap (v₁ p) (close2UnitS1 p)) := by
    convert continuous_close2CircleMap.comp hpair using 1; funext p; rfl
  have hu2 : Continuous (fun p : close2StraightAnnulusOpen => boostD2Square p.1.2) :=
    boostD2Square.continuous.comp hv
  have hv3 : Continuous (fun p : close2StraightAnnulusOpen =>
      (WithLp.toLp 2 ![(boostD2Square p.1.2) 0, v₁ p, (boostD2Square p.1.2) 1] : Euc 3)) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hu2
    · exact hv1
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hu2
  exact hcircle.prodMk hv3

private lemma continuous_close2CubeToStraightFun : Continuous close2CubeToStraightFun := by
  unfold close2CubeToStraightFun
  have hv (i : Fin 3) : Continuous (fun q : a4CubeOpen (1 + 1 / 8) => q.1.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp continuous_subtype_val)
  have hθin : Continuous (fun q : a4CubeOpen (1 + 1 / 8) => q.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hθ : Continuous (fun q : a4CubeOpen (1 + 1 / 8) => close2CircleInv (q.1.2 1) q.1.1) :=
    continuous_close2CircleInv.comp ((hv 1).prodMk hθin)
  have hs : Continuous (fun q : a4CubeOpen (1 + 1 / 8) => (close2CircleInv (q.1.2 1) q.1.1).1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp hθ)
  have hr : Continuous (fun q : a4CubeOpen (1 + 1 / 8) =>
      close2ROfV1S (q.1.2 1) ((close2CircleInv (q.1.2 1) q.1.1).1 1)) :=
    continuousOn_close2ROfV1S.comp_continuous ((hv 1).prodMk hs) fun q => by
      refine ⟨trivial, ?_⟩
      have hsq := s1_sq_sum_close2 (close2CircleInv (q.1.2 1) q.1.1)
      have : ((close2CircleInv (q.1.2 1) q.1.1).1 1) ^ 2 ≤ 1 := by
        nlinarith only [hsq, sq_nonneg ((close2CircleInv (q.1.2 1) q.1.1).1 0)]
      rw [← sq_abs] at this
      exact abs_le.mp (by nlinarith only [this, abs_nonneg ((close2CircleInv (q.1.2 1) q.1.1).1 1)])
  have hw : Continuous (fun q : a4CubeOpen (1 + 1 / 8) =>
      close2ROfV1S (q.1.2 1) ((close2CircleInv (q.1.2 1) q.1.1).1 1) • (close2CircleInv (q.1.2 1) q.1.1).1) :=
    hr.smul (continuous_subtype_val.comp hθ)
  have hz : Continuous (fun q : a4CubeOpen (1 + 1 / 8) =>
      (WithLp.toLp 2 ![q.1.2 0, q.1.2 2] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hv 0
    · exact hv 2
  exact hw.prodMk (boostD2Square.symm.continuous.comp hz)

private lemma close2StraightToCubeFun_mem (p : close2StraightAnnulusOpen) :
    close2StraightToCubeFun p ∈ a4CubeOpen (1 + 1 / 8) := by
  change a4CubeNorm (WithLp.toLp 2 ![(boostD2Square p.1.2) 0,
    close2V1OfRS ‖p.1.1‖ ((close2UnitS1 p).1 1), (boostD2Square p.1.2) 1]) < 1 + 1 / 8
  have hθ1 : -1 ≤ (close2UnitS1 p).1 1 ∧ (close2UnitS1 p).1 1 ≤ 1 := by
    have hsq := s1_sq_sum_close2 (close2UnitS1 p)
    have : ((close2UnitS1 p).1 1) ^ 2 ≤ 1 := by nlinarith only [hsq, sq_nonneg ((close2UnitS1 p).1 0)]
    rw [← sq_abs] at this; exact abs_le.mp (by nlinarith only [this, abs_nonneg ((close2UnitS1 p).1 1)])
  have hv1 := (close2V1OfRS_Ioo_iff hθ1.1 hθ1.2).mp ⟨p.2.1, p.2.2.1⟩
  have hu_inf : max |(boostD2Square p.1.2) 0| |(boostD2Square p.1.2) 1| = ‖p.1.2‖ :=
    boostD2SquareFun_infNorm p.1.2
  have h0 : |(boostD2Square p.1.2) 0| < 1 + 1 / 8 :=
    lt_of_le_of_lt ((le_max_left _ _).trans hu_inf.le) (by linarith only [p.2.2.2])
  have h2 : |(boostD2Square p.1.2) 1| < 1 + 1 / 8 :=
    lt_of_le_of_lt ((le_max_right _ _).trans hu_inf.le) (by linarith only [p.2.2.2])
  have h1 : |close2V1OfRS ‖p.1.1‖ ((close2UnitS1 p).1 1)| < 1 + 1 / 8 :=
    abs_lt.mpr ⟨by linarith only [hv1.1], by linarith only [hv1.2]⟩
  exact max_lt (max_lt h0 h1) h2

private lemma close2CubeToStraightFun_mem (q : a4CubeOpen (1 + 1 / 8)) :
    close2CubeToStraightFun q ∈ close2StraightAnnulusOpen := by
  set v₁ := q.1.2 1
  set θ := close2CircleInv v₁ q.1.1
  set r := close2ROfV1S v₁ (θ.1 1)
  set z : Euc 2 := WithLp.toLp 2 ![q.1.2 0, q.1.2 2]
  have hq2 : max (max |q.1.2 0| |q.1.2 1|) |q.1.2 2| < 1 + 1 / 8 := q.2
  have hv0 : |q.1.2 0| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hq2
  have hv1 : |v₁| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hq2
  have hv2 : |q.1.2 2| < 1 + 1 / 8 := lt_of_le_of_lt (le_max_right _ _) hq2
  have hθ1 : -1 ≤ θ.1 1 ∧ θ.1 1 ≤ 1 := by
    have hsq := s1_sq_sum_close2 θ
    have : (θ.1 1) ^ 2 ≤ 1 := by nlinarith only [hsq, sq_nonneg (θ.1 0)]
    rw [← sq_abs] at this; exact abs_le.mp (by nlinarith only [this, abs_nonneg (θ.1 1)])
  have hr_ioo : 15 / 136 < r ∧ r < 165 / 16 := by
    rw [close2V1OfRS_Ioo_iff hθ1.1 hθ1.2, close2V1OfRS_close2ROfV1S hθ1.1 hθ1.2]
    exact ⟨by linarith only [(abs_lt.mp hv1).1], by linarith only [(abs_lt.mp hv1).2]⟩
  have hnr : ‖r • θ.1‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans (by norm_num) hr_ioo.1),
      mem_sphere_zero_iff_norm.mp θ.2, mul_one]
  change 15 / 136 < ‖r • θ.1‖ ∧ ‖r • θ.1‖ < 165 / 16 ∧ ‖boostD2Square.symm z‖ < 9 / 8
  refine ⟨hnr.symm ▸ hr_ioo.1, hnr.symm ▸ hr_ioo.2, ?_⟩
  change ‖boostD2SquareInvFun z‖ < 9 / 8
  rw [boostD2SquareInvFun_norm]
  have hz0 : z 0 = q.1.2 0 := rfl
  have hz1 : z 1 = q.1.2 2 := rfl
  rw [hz0, hz1]
  have hmx := max_lt hv0 hv2
  linarith only [hmx]

/-- Step B: Homeomorphism `close2StraightAnnulusOpen ≃ₜ a4CubeOpen (1 + 1 / 8)`. -/
def close2StraightAnnulusToCube : close2StraightAnnulusOpen ≃ₜ a4CubeOpen (1 + 1 / 8) where
  toFun := fun p => ⟨close2StraightToCubeFun p, close2StraightToCubeFun_mem p⟩
  invFun := fun q => ⟨close2CubeToStraightFun q, close2CubeToStraightFun_mem q⟩
  left_inv := fun p => by
    apply Subtype.ext
    set w := p.1.1
    set v := p.1.2
    have hr_pos : 0 < ‖w‖ := lt_trans (by norm_num) p.2.1
    set θ := close2UnitS1 p
    have hθ1 : -1 ≤ θ.1 1 ∧ θ.1 1 ≤ 1 := by
      have hsq := s1_sq_sum_close2 θ
      have : (θ.1 1) ^ 2 ≤ 1 := by nlinarith only [hsq, sq_nonneg (θ.1 0)]
      rw [← sq_abs] at this; exact abs_le.mp (by nlinarith only [this, abs_nonneg (θ.1 1)])
    apply Prod.ext
    · change close2ROfV1S (close2V1OfRS ‖w‖ (θ.1 1))
          ((close2CircleInv (close2V1OfRS ‖w‖ (θ.1 1)) (close2CircleMap (close2V1OfRS ‖w‖ (θ.1 1)) θ)).1 1) •
        (close2CircleInv (close2V1OfRS ‖w‖ (θ.1 1)) (close2CircleMap (close2V1OfRS ‖w‖ (θ.1 1)) θ)).1 = w
      rw [close2CircleInv_close2CircleMap, close2ROfV1S_close2V1OfRS hθ1.1 hθ1.2]
      change ‖w‖ • (‖w‖⁻¹ • w) = w
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    · change boostD2Square.symm (WithLp.toLp 2 ![(boostD2Square v) 0, (boostD2Square v) 1]) = v
      have hEq : (WithLp.toLp 2 ![(boostD2Square v) 0, (boostD2Square v) 1] : Euc 2) = boostD2Square v := by
        ext i; fin_cases i <;> rfl
      rw [hEq, boostD2Square.symm_apply_apply]
  right_inv := fun q => by
    apply Subtype.ext
    set v₁ := q.1.2 1
    set θ := close2CircleInv v₁ q.1.1
    set r := close2ROfV1S v₁ (θ.1 1)
    set z : Euc 2 := WithLp.toLp 2 ![q.1.2 0, q.1.2 2]
    have hq2 : max (max |q.1.2 0| |q.1.2 1|) |q.1.2 2| < 1 + 1 / 8 := q.2
    have hv1 : |v₁| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hq2
    have hθ1 : -1 ≤ θ.1 1 ∧ θ.1 1 ≤ 1 := by
      have hsq := s1_sq_sum_close2 θ
      have : (θ.1 1) ^ 2 ≤ 1 := by nlinarith only [hsq, sq_nonneg (θ.1 0)]
      rw [← sq_abs] at this; exact abs_le.mp (by nlinarith only [this, abs_nonneg (θ.1 1)])
    have hr_ioo : 15 / 136 < r ∧ r < 165 / 16 := by
      rw [close2V1OfRS_Ioo_iff hθ1.1 hθ1.2, close2V1OfRS_close2ROfV1S hθ1.1 hθ1.2]
      exact ⟨by linarith only [(abs_lt.mp hv1).1], by linarith only [(abs_lt.mp hv1).2]⟩
    have hr_pos : 0 < r := lt_trans (by norm_num) hr_ioo.1
    have hnr : ‖r • θ.1‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    have hθ_back : ∀ hp : close2CubeToStraightFun q ∈ close2StraightAnnulusOpen,
        close2UnitS1 ⟨close2CubeToStraightFun q, hp⟩ = θ := fun _ => by
      apply Subtype.ext
      change ‖r • θ.1‖⁻¹ • (r • θ.1) = θ.1
      rw [hnr, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    have hv1_back : close2V1OfRS ‖r • θ.1‖ ((‖r • θ.1‖⁻¹ • (r • θ.1)) 1) = v₁ := by
      rw [hnr, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
      exact close2V1OfRS_close2ROfV1S hθ1.1 hθ1.2
    ext1
    · change close2CircleMap (close2V1OfRS ‖r • θ.1‖ ((‖r • θ.1‖⁻¹ • (r • θ.1)) 1))
        (close2UnitS1 ⟨close2CubeToStraightFun q, _⟩) = q.1.1
      rw [hv1_back, hθ_back]; exact close2CircleMap_close2CircleInv v₁ q.1.1
    · ext i; fin_cases i
      · change (boostD2Square (boostD2Square.symm z)) 0 = q.1.2 0
        rw [boostD2Square.apply_symm_apply]; rfl
      · change close2V1OfRS ‖r • θ.1‖ ((‖r • θ.1‖⁻¹ • (r • θ.1)) 1) = q.1.2 1
        exact hv1_back
      · change (boostD2Square (boostD2Square.symm z)) 1 = q.1.2 2
        rw [boostD2Square.apply_symm_apply]; rfl
  continuous_toFun := continuous_close2StraightToCubeFun.subtype_mk close2StraightToCubeFun_mem
  continuous_invFun := continuous_close2CubeToStraightFun.subtype_mk close2CubeToStraightFun_mem

/-- **Composite Excision Homeomorphism**: `boostAnnulusOpen (1 / 8) ≃ₜ a4CubeOpen (1 + 1 / 8)`. -/
def close2ExcisionHomeo : boostAnnulusOpen (1 / 8) ≃ₜ a4CubeOpen (1 + 1 / 8) :=
  close2AnnulusToStraightAnnulus.trans close2StraightAnnulusToCube

/-- Exact box correspondence: `boostAnnulusBox` (`outerCollarClosedHalf`) ↔ `a4CubeBox 1`. -/
theorem close2ExcisionHomeo_mem_box_iff (x : boostAnnulusOpen (1 / 8)) :
    x.1 ∈ boostAnnulusBox ↔ (close2ExcisionHomeo x).1 ∈ a4CubeBox 1 := by
  rw [← close2Decouple_mem_box_iff x.1]
  set w := (close2Decouple x.1).1
  set v := (close2Decouple x.1).2
  set r := ‖w‖
  have hx_open : close2Decouple x.1 ∈ close2StraightAnnulusOpen :=
    (close2Decouple_mem_open_iff x.1).mpr x.2
  have hr_pos : 0 < r := lt_trans (by norm_num) hx_open.1
  set s := (r⁻¹ • w) 1
  have hs_bounds : -1 ≤ s ∧ s ≤ 1 := by
    have h1 : |s| ≤ ‖r⁻¹ • w‖ := by simpa [s] using PiLp.norm_apply_le (r⁻¹ • w) (1 : Fin 2)
    have hnorm : ‖r⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    rw [hnorm] at h1; exact abs_le.mp h1
  set u2 := boostD2Square v
  have hu_inf : max |u2 0| |u2 1| = ‖v‖ := boostD2SquareFun_infNorm v
  change (1 / 8 ≤ r ∧ r ≤ 10 ∧ ‖v‖ ≤ 1) ↔
    a4CubeNorm (WithLp.toLp 2 ![u2 0, close2V1OfRS r s, u2 1]) ≤ 1
  rw [a4CubeNorm_le_iff]
  change (1 / 8 ≤ r ∧ r ≤ 10 ∧ ‖v‖ ≤ 1) ↔ (|u2 0| ≤ 1 ∧ |close2V1OfRS r s| ≤ 1 ∧ |u2 1| ≤ 1)
  rw [abs_le (a := close2V1OfRS r s), ← close2V1OfRS_Icc_iff hs_bounds.1 hs_bounds.2]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(le_max_left _ _).trans (hu_inf.le.trans h3), ⟨h1, h2⟩,
      (le_max_right _ _).trans (hu_inf.le.trans h3)⟩
  · rintro ⟨h0, ⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, hu_inf ▸ max_le h0 h3⟩

/-- Sheet F equivalence in `w`-space: `w 1 = -1/2 ↔ v₁ = max 0 (4 * s')`. -/
private lemma close2_sheetF_polar_iff {w : Euc 2} (hlo : 15 / 136 < ‖w‖) (hhi : ‖w‖ < 165 / 16) :
    let r := ‖w‖
    let s := (r⁻¹ • w) 1
    let v₁ := close2V1OfRS r s
    let s' := close2AngMap v₁ s
    w 1 = -1 / 2 ↔ v₁ = max 0 (4 * s') := by
  intro r s v₁ s'
  have hr_pos : 0 < r := lt_trans (by norm_num) hlo
  have hs_eq : s = w 1 / r := by change r⁻¹ * w 1 = w 1 / r; rw [div_eq_inv_mul]
  have hs_bounds : -1 ≤ s ∧ s ≤ 1 := by
    have h1 : |s| ≤ ‖r⁻¹ • w‖ := by simpa [s] using PiLp.norm_apply_le (r⁻¹ • w) (1 : Fin 2)
    have hnorm : ‖r⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    rw [hnorm] at h1; exact abs_le.mp h1
  have hv1_ioo : -9 / 8 < v₁ ∧ v₁ < 9 / 8 := (close2V1OfRS_Ioo_iff hs_bounds.1 hs_bounds.2).mp ⟨hlo, hhi⟩
  have hsq : w 0 ^ 2 + w 1 ^ 2 = r ^ 2 := by
    dsimp only [r]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  constructor
  · intro hw1
    have hr_eq : r = close2LegFR |w 0| := by
      unfold close2LegFR
      rw [sq_abs, show w 0 ^ 2 + 1 / 4 = r ^ 2 by rw [← hsq, hw1]; ring, Real.sqrt_sq hr_pos.le]
    have hs_eq' : s = close2LegFS |w 0| := by
      rw [hs_eq, hw1, hr_eq]; unfold close2LegFS; ring
    by_cases hw0 : |w 0| ≤ Real.sqrt (1 / 2)
    · have hr_le : r ≤ Real.sqrt 3 / 2 := by
        rw [hr_eq, ← close2LegFR_sqrt_half]; unfold close2LegFR
        exact Real.sqrt_le_sqrt (by nlinarith only [hw0, abs_nonneg (w 0)])
      have hs_le_crit : s ≤ close2SCrit := by
        have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        rw [hs_eq, hw1]; unfold close2SCrit
        rw [div_le_div_iff₀ hr_pos h3p]; nlinarith only [hr_le]
      have hρ_eq : close2RhoLens s = r := by
        unfold close2RhoLens; rw [if_pos hs_le_crit, hs_eq, hw1]
        field_simp [hr_pos.ne']
      have hv1_0 : v₁ = 0 := (close2V1OfRS_eq_zero_iff hs_bounds.1 hs_bounds.2).mpr hρ_eq.symm
      have hs'_le : s' ≤ 0 := by
        dsimp only [s']; rw [hv1_0]; unfold close2AngMap
        rw [close2SGOfV1_nonpos le_rfl, close2AngT_eq_zero le_rfl, if_pos hs_le_crit, sub_zero, one_mul]
        have hG1 : 0 < close2SCrit + 1 := by linarith only [close2SCrit_bounds.1]
        have : (s + 1) / (close2SCrit + 1) ≤ 1 := (div_le_one hG1).mpr (by linarith only [hs_le_crit])
        linarith only [this]
      rw [hv1_0, max_eq_left (by linarith only [hs'_le])]
    · push Not at hw0
      have hv1_eq : v₁ = close2LegFV1 |w 0| := by dsimp only [v₁]; rw [hr_eq, hs_eq']; rfl
      have hv1_pos : 0 < v₁ := by
        rw [hv1_eq, ← close2LegFV1_start]
        exact strictMonoOn_close2LegFV1 (mem_Ici.mpr le_rfl) hw0.le hw0
      have hw0_eq : close2W0FOfV1 v₁ = |w 0| := by
        have hEq : close2LegFV1 (close2W0FOfV1 v₁) = close2LegFV1 |w 0| :=
          (close2LegFV1_close2W0FOfV1 hv1_pos.le hv1_ioo.2.le).trans hv1_eq
        exact strictMonoOn_close2LegFV1.injOn (close2W0FOfV1_mem v₁).1 hw0.le hEq
      have hs_eqF : s = close2SFOfV1 v₁ := by unfold close2SFOfV1; rw [hw0_eq, hs_eq']
      have hFG := close2SGOfV1_lt_close2SFOfV1 hv1_pos hv1_ioo.2.le
      have hs'_eq : s' = v₁ / 4 := by
        dsimp only [s']; unfold close2AngMap
        rw [hs_eqF, if_neg (not_le.mpr hFG), if_pos le_rfl, sub_self, mul_zero, zero_div, add_zero,
          close2AngT_eq_div_four hv1_pos.le hv1_ioo.2.le]
      rw [hs'_eq, show 4 * (v₁ / 4) = v₁ by ring, max_eq_right hv1_pos.le]
  · intro hv1_eq
    rcases le_or_gt s' 0 with hs'_le | hs'_pos
    · have hv1_0 : v₁ = 0 := by rw [hv1_eq, max_eq_left (by linarith only [hs'_le])]
      have hr_eq : r = close2RhoLens s := (close2V1OfRS_eq_zero_iff hs_bounds.1 hs_bounds.2).mp hv1_0
      have hs_le_crit : s ≤ close2SCrit := by
        by_contra hgt; push Not at hgt
        have hs'_pos' : 0 < s' := by
          dsimp only [s']; rw [hv1_0]; unfold close2AngMap
          rw [close2SGOfV1_nonpos le_rfl, close2SFOfV1_nonpos le_rfl, close2AngT_eq_zero le_rfl,
            if_neg (not_le.mpr hgt), if_pos hgt.le, zero_add, sub_zero, one_mul]
          exact div_pos (by linarith only [hgt]) (by linarith only [close2SCrit_bounds.2])
        linarith only [hs'_le, hs'_pos']
      have hρ : close2RhoLens s = -1 / (2 * s) := by unfold close2RhoLens; rw [if_pos hs_le_crit]
      have hs_ne : s ≠ 0 := (lt_of_le_of_lt hs_le_crit close2SCrit_bounds.2).ne
      rw [hρ] at hr_eq
      have hmul : r * s = -1 / 2 := by rw [hr_eq]; field_simp [hs_ne]
      have hws : r * s = w 1 := by rw [hs_eq]; exact mul_div_cancel₀ _ hr_pos.ne'
      linarith only [hmul, hws]
    · have hv1_pos : 0 < v₁ := by rw [hv1_eq, max_eq_right (by linarith only [hs'_pos])]; linarith only [hs'_pos]
      have hs'_eq : s' = v₁ / 4 := by
        rw [max_eq_right (by linarith only [hs'_pos])] at hv1_eq; linarith only [hv1_eq]
      have hFG := close2SGOfV1_lt_close2SFOfV1 hv1_pos hv1_ioo.2.le
      have hT : close2AngT v₁ = v₁ / 4 := close2AngT_eq_div_four hv1_pos.le hv1_ioo.2.le
      have hs_eqF : s = close2SFOfV1 v₁ := by
        have hinv := close2AngInv_close2AngMap v₁ s
        change close2AngInv v₁ s' = s at hinv
        rw [← hinv, hs'_eq]; unfold close2AngInv
        rw [hT, if_neg (by linarith only [hv1_pos]), if_pos le_rfl, sub_self, mul_zero, zero_div, add_zero]
      have hr_eq : r = close2LegFR (close2W0FOfV1 v₁) := by
        have h1 := close2ROfV1S_close2V1OfRS (r := r) hs_bounds.1 hs_bounds.2
        have h2 := close2LegFV1_close2W0FOfV1 hv1_pos.le hv1_ioo.2.le
        change close2ROfV1S v₁ s = r at h1
        change close2V1OfRS (close2LegFR (close2W0FOfV1 v₁)) (close2SFOfV1 v₁) = v₁ at h2
        have h1' : close2ROfV1S (close2V1OfRS (close2LegFR (close2W0FOfV1 v₁)) (close2SFOfV1 v₁))
            (close2SFOfV1 v₁) = r := by rw [h2, ← hs_eqF]; exact h1
        have hsF_b := close2SFOfV1_bounds v₁
        rw [← h1']
        exact close2ROfV1S_close2V1OfRS (by linarith only [hsF_b.1, close2SCrit_bounds.1])
          (by linarith only [hsF_b.2])
      have hws : w 1 = r * s := by rw [hs_eq, mul_div_cancel₀ _ hr_pos.ne']
      rw [hws, hr_eq, hs_eqF]; unfold close2SFOfV1 close2LegFS
      field_simp [(close2LegFR_pos (close2W0FOfV1 v₁)).ne']

/-- Sheet G equivalence in `w`-space: `w 1 = close2G0 (w 0) ↔ v₁ = max 0 (-4 * s')`. -/
private lemma close2_sheetG_polar_iff {w : Euc 2} (hlo : 15 / 136 < ‖w‖) (hhi : ‖w‖ < 165 / 16) :
    let r := ‖w‖
    let s := (r⁻¹ • w) 1
    let v₁ := close2V1OfRS r s
    let s' := close2AngMap v₁ s
    w 1 = close2G0 (w 0) ↔ v₁ = max 0 (-4 * s') := by
  intro r s v₁ s'
  have hr_pos : 0 < r := lt_trans (by norm_num) hlo
  have hs_eq : s = w 1 / r := by change r⁻¹ * w 1 = w 1 / r; rw [div_eq_inv_mul]
  have hs_bounds : -1 ≤ s ∧ s ≤ 1 := by
    have h1 : |s| ≤ ‖r⁻¹ • w‖ := by simpa [s] using PiLp.norm_apply_le (r⁻¹ • w) (1 : Fin 2)
    have hnorm : ‖r⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    rw [hnorm] at h1; exact abs_le.mp h1
  have hv1_ioo : -9 / 8 < v₁ ∧ v₁ < 9 / 8 := (close2V1OfRS_Ioo_iff hs_bounds.1 hs_bounds.2).mp ⟨hlo, hhi⟩
  have hsq : w 0 ^ 2 + w 1 ^ 2 = r ^ 2 := by
    dsimp only [r]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hg_abs : close2G0 |w 0| = close2G0 (w 0) := by
    rcases le_or_gt 0 (w 0) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, close2G0_even]
  constructor
  · intro hw1
    have hr_eq : r = close2LegGR |w 0| := by
      unfold close2LegGR
      rw [sq_abs, hg_abs, ← hw1, hsq, Real.sqrt_sq hr_pos.le]
    have hs_eq' : s = close2LegGS |w 0| := by
      rw [hs_eq, hw1, ← hg_abs, hr_eq]; rfl
    by_cases hw0 : |w 0| ≤ Real.sqrt (1 / 2)
    · have hs_top : s = close2STop |w 0| := hs_eq'
      have hs_mem := close2STop_mapsTo ⟨abs_nonneg (w 0), hw0⟩
      rw [← hs_top] at hs_mem
      have hw0_back : close2W0TopClamped s = |w 0| := by
        rw [hs_top]; exact close2W0TopClamped_close2STop (abs_nonneg (w 0)) hw0
      have hρ_eq : close2RhoLens s = r := by
        rw [close2RhoLens_eq_top hs_mem.1, hw0_back, hr_eq]; rfl
      have hv1_0 : v₁ = 0 := (close2V1OfRS_eq_zero_iff hs_bounds.1 hs_bounds.2).mpr hρ_eq.symm
      have hs'_ge : 0 ≤ s' := by
        dsimp only [s']; rw [hv1_0]; unfold close2AngMap
        rw [close2SGOfV1_nonpos le_rfl, close2SFOfV1_nonpos le_rfl, close2AngT_eq_zero le_rfl]
        by_cases heq : s ≤ close2SCrit
        · have hEq : s = close2SCrit := le_antisymm heq hs_mem.1
          rw [if_pos heq, hEq, sub_zero, one_mul, div_self (by linarith only [close2SCrit_bounds.1])]; norm_num
        · rw [if_neg heq, if_pos hs_mem.1, zero_add, sub_zero, one_mul]
          exact div_nonneg (by linarith only [hs_mem.1]) (by linarith only [close2SCrit_bounds.2])
      rw [hv1_0, max_eq_left (by linarith only [hs'_ge])]
    · push Not at hw0
      have hv1_eq : v₁ = close2LegGV1 |w 0| := by dsimp only [v₁]; rw [hr_eq, hs_eq']; rfl
      have hv1_pos : 0 < v₁ := by
        rw [hv1_eq, ← close2LegGV1_start]
        exact strictMonoOn_close2LegGV1 (mem_Ici.mpr le_rfl) hw0.le hw0
      have hw0_eq : close2W0GOfV1 v₁ = |w 0| := by
        have hEq : close2LegGV1 (close2W0GOfV1 v₁) = close2LegGV1 |w 0| :=
          (close2LegGV1_close2W0GOfV1 hv1_pos.le hv1_ioo.2.le).trans hv1_eq
        exact strictMonoOn_close2LegGV1.injOn (close2W0GOfV1_mem v₁).1 hw0.le hEq
      have hs_eqG : s = close2SGOfV1 v₁ := by unfold close2SGOfV1; rw [hw0_eq, hs_eq']
      have hs'_eq : s' = -(v₁ / 4) := by
        dsimp only [s']; unfold close2AngMap
        rw [hs_eqG, if_pos le_rfl, mul_div_cancel_right₀ _ (by linarith only [(close2SGOfV1_bounds v₁).1]),
          close2AngT_eq_div_four hv1_pos.le hv1_ioo.2.le]; ring
      rw [hs'_eq, show -4 * -(v₁ / 4) = v₁ by ring, max_eq_right hv1_pos.le]
  · intro hv1_eq
    rcases le_or_gt 0 s' with hs'_ge | hs'_neg
    · have hv1_0 : v₁ = 0 := by rw [hv1_eq, max_eq_left (by linarith only [hs'_ge])]
      have hr_eq : r = close2RhoLens s := (close2V1OfRS_eq_zero_iff hs_bounds.1 hs_bounds.2).mp hv1_0
      have hs_ge_crit : close2SCrit ≤ s := by
        by_contra hlt; push Not at hlt
        have hs'_neg' : s' < 0 := by
          dsimp only [s']; rw [hv1_0]; unfold close2AngMap
          rw [close2SGOfV1_nonpos le_rfl, close2AngT_eq_zero le_rfl, if_pos hlt.le, sub_zero, one_mul]
          have : (s + 1) / (close2SCrit + 1) < 1 :=
            (div_lt_one (by linarith only [close2SCrit_bounds.1])).mpr (by linarith only [hlt])
          linarith only [this]
        linarith only [hs'_ge, hs'_neg']
      set w₀ := close2W0TopClamped s
      have hw0_nn : 0 ≤ w₀ := (close2W0TopClamped_mem s).1
      have hρ_eq : r = Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) := by
        rw [hr_eq, close2RhoLens_eq_top hs_ge_crit]
      have hs_top : s = close2G0 w₀ / r := by
        rw [hρ_eq]; exact (close2STop_close2W0TopClamped hs_ge_crit hs_bounds.2).symm
      have hw1_eq : w 1 = close2G0 w₀ := by
        have h1 : r * s = w 1 := by rw [hs_eq, mul_div_cancel₀ _ hr_pos.ne']
        have h2 : r * s = close2G0 w₀ := by rw [hs_top, mul_div_cancel₀ _ hr_pos.ne']
        linarith only [h1, h2]
      have hw0_sq : w 0 ^ 2 = w₀ ^ 2 := by
        have hr_sq : r ^ 2 = w₀ ^ 2 + close2G0 w₀ ^ 2 := by
          rw [hρ_eq, Real.sq_sqrt (by positivity)]
        rw [hw1_eq] at hsq
        linarith only [hsq, hr_sq]
      rw [hw1_eq]; unfold close2G0; rw [hw0_sq]
    · have hv1_pos : 0 < v₁ := by rw [hv1_eq, max_eq_right (by linarith only [hs'_neg])]; linarith only [hs'_neg]
      have hs'_eq : s' = -(v₁ / 4) := by
        rw [max_eq_right (by linarith only [hs'_neg])] at hv1_eq; linarith only [hv1_eq]
      have hT : close2AngT v₁ = v₁ / 4 := close2AngT_eq_div_four hv1_pos.le hv1_ioo.2.le
      have hs_eqG : s = close2SGOfV1 v₁ := by
        have hinv := close2AngInv_close2AngMap v₁ s
        change close2AngInv v₁ s' = s at hinv
        rw [← hinv, hs'_eq]; unfold close2AngInv
        rw [hT, if_pos le_rfl, show -(v₁ / 4) + 1 = 1 - v₁ / 4 by ring,
          mul_div_cancel_right₀ _ (by linarith only [hv1_ioo.2])]; ring
      set w₀ := close2W0GOfV1 v₁
      have hr_eq : r = close2LegGR w₀ := by
        have h1 := close2ROfV1S_close2V1OfRS (r := r) hs_bounds.1 hs_bounds.2
        have h2 := close2LegGV1_close2W0GOfV1 hv1_pos.le hv1_ioo.2.le
        change close2ROfV1S v₁ s = r at h1
        change close2V1OfRS (close2LegGR w₀) (close2SGOfV1 v₁) = v₁ at h2
        have h1' : close2ROfV1S (close2V1OfRS (close2LegGR w₀) (close2SGOfV1 v₁))
            (close2SGOfV1 v₁) = r := by rw [h2, ← hs_eqG]; exact h1
        have hsG_b := close2SGOfV1_bounds v₁
        rw [← h1']
        exact close2ROfV1S_close2V1OfRS hsG_b.1.le (by linarith only [hsG_b.2])
      have hw1_eq : w 1 = close2G0 w₀ := by
        have hws : w 1 = r * s := by rw [hs_eq, mul_div_cancel₀ _ hr_pos.ne']
        rw [hws, hr_eq, hs_eqG]; unfold close2SGOfV1 close2LegGS
        exact mul_div_cancel₀ _ (close2G0_rad_pos w₀).ne'
      have hw0_sq : w 0 ^ 2 = w₀ ^ 2 := by
        have hr_sq : r ^ 2 = w₀ ^ 2 + close2G0 w₀ ^ 2 := by
          rw [hr_eq]; unfold close2LegGR; exact Real.sq_sqrt (by positivity)
        rw [hw1_eq] at hsq
        linarith only [hsq, hr_sq]
      rw [hw1_eq]; unfold close2G0; rw [hw0_sq]

/-- **Exact obstacle correspondence** (independent of `r_e` for all `0 < r_e ≤ 1 / 4`):
`close2CollarEmbed r_e x ∈ parabSheetF ∪ parabSheetG ↔ close2ExcisionHomeo x ∈ boostFlatObstacle 4`! -/
theorem close2ExcisionHomeo_mem_sheets_iff {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    (x : boostAnnulusOpen (1 / 8)) :
    close2CollarEmbed r_e x.1 ∈ Set.range parabSheetF ∪ Set.range parabSheetG ↔
      (close2ExcisionHomeo x).1 ∈ boostFlatObstacle 4 := by
  have hx_open : close2Decouple x.1 ∈ close2StraightAnnulusOpen :=
    (close2Decouple_mem_open_iff x.1).mpr x.2
  rw [mem_union, close2CollarEmbed_mem_parabSheetF_iff hr hr4,
    close2CollarEmbed_mem_parabSheetG_iff hr hr4]
  have hF_v : (euc4ToEuc2Prod x.1).2 0 = 0 ↔ (close2ExcisionHomeo x).1.2 0 = 0 :=
    (boostD2Square_coord_eq_zero_iff (euc4ToEuc2Prod x.1).2 0).symm
  have hG_v : (euc4ToEuc2Prod x.1).2 1 = 0 ↔ (close2ExcisionHomeo x).1.2 2 = 0 :=
    (boostD2Square_coord_eq_zero_iff (euc4ToEuc2Prod x.1).2 1).symm
  have hF_w := close2_sheetF_polar_iff (w := (close2Decouple x.1).1) hx_open.1 hx_open.2.1
  have hG_w := close2_sheetG_polar_iff (w := (close2Decouple x.1).1) hx_open.1 hx_open.2.1
  have hF_eq : close2ToStraightW x.1 2 = -1 / 2 ↔
      (close2ExcisionHomeo x).1.2 1 = max 0 (4 * (close2ExcisionHomeo x).1.1.1 1) := hF_w
  have hG_eq : close2ToStraightW x.1 2 = close2G0 (close2ToStraightW x.1 1) ↔
      (close2ExcisionHomeo x).1.2 1 = max 0 (-4 * (close2ExcisionHomeo x).1.1.1 1) := hG_w
  change ((euc4ToEuc2Prod x.1).2 0 = 0 ∧ close2ToStraightW x.1 2 = -1 / 2) ∨
      ((euc4ToEuc2Prod x.1).2 1 = 0 ∧ close2ToStraightW x.1 2 = close2G0 (close2ToStraightW x.1 1)) ↔
    ((close2ExcisionHomeo x).1.2 0 = 0 ∧
        (close2ExcisionHomeo x).1.2 1 = max 0 (4 * (close2ExcisionHomeo x).1.1.1 1)) ∨
      ((close2ExcisionHomeo x).1.2 2 = 0 ∧
        (close2ExcisionHomeo x).1.2 1 = max 0 (-4 * (close2ExcisionHomeo x).1.1.1 1))
  rw [hF_v, hG_v, hF_eq, hG_eq]

/-- `boostAnnulusOpen (1 / 8)` lies strictly inside `close2CollarDomain`. -/
lemma boostAnnulusOpen_eighth_subset_close2CollarDomain :
    boostAnnulusOpen (1 / 8) ⊆ close2CollarDomain := by
  intro x ⟨h1, h2, h3⟩
  exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩

/-- **Manifold-side relative collar excision wrapper for `close2CollarEmbed`**:
Given any locally finite, pairwise disjoint, controlled family of smooth regular collar maps
`Φ k = Φ_tw k ∘ close2CollarEmbed (r_e k)` (injective on `boostAnnulusOpen (1 / 8)` and open
embeddings onto `U k := Φ k '' boostAnnulusOpen (1 / 8)`) whose pullback of the ambient obstacle
`A` matches `parabSheetF ∪ parabSheetG`, produces a complete `P1ARelativeCollarExcision B r η_fill A`! -/
def close2_relativeCollarExcision
    {M : Type} [MetricSpace M] {κ : Type}
    {B : κ → Set M} {r : M → HalfLine} {η_fill : ControlRadius} {A : Set M}
    (U : κ → Set M) (U_open : ∀ k, IsOpen (U k))
    (U_lf : LocallyFinite U) (U_pw : Pairwise (Disjoint on U))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega)) (U k))
    (r_e : κ → ℝ) (hr0 : ∀ k, 0 < r_e k) (hr4 : ∀ k, r_e k ≤ 1 / 4)
    (Φ_homeo : ∀ k, boostAnnulusOpen (1 / 8) ≃ₜ U k)
    (hB : ∀ k (x : boostAnnulusOpen (1 / 8)), (Φ_homeo k x).1 ∈ B k ↔ x.1 ∈ boostAnnulusBox)
    (hB_sub : ∀ k, B k ⊆ U k)
    (hA : ∀ k (x : boostAnnulusOpen (1 / 8)),
      (Φ_homeo k x).1 ∈ A ↔
        close2CollarEmbed (r_e k) x.1 ∈ Set.range parabSheetF ∪ Set.range parabSheetG) :
    P1ARelativeCollarExcision B r η_fill A :=
  p1aRelativeCollarExcision_of_flatTransverseCharts_Boost
    U U_open U_lf U_pw hB_sub small
    (fun _ => 4) (fun _ => le_rfl)
    (fun _ => 1 / 8) (fun _ => by norm_num)
    (fun k => (Φ_homeo k).symm.trans close2ExcisionHomeo)
    (fun k y => by
      have hy : Φ_homeo k ((Φ_homeo k).symm y) = y := (Φ_homeo k).apply_symm_apply y
      have h1 := hB k ((Φ_homeo k).symm y)
      rw [hy] at h1
      exact h1.trans (close2ExcisionHomeo_mem_box_iff ((Φ_homeo k).symm y)))
    (fun k y => by
      have hy : Φ_homeo k ((Φ_homeo k).symm y) = y := (Φ_homeo k).apply_symm_apply y
      have h1 := hA k ((Φ_homeo k).symm y)
      rw [hy] at h1
      exact h1.trans (close2ExcisionHomeo_mem_sheets_iff (hr0 k) (hr4 k) ((Φ_homeo k).symm y)))

end CompositeExcisionHomeo

end Poincare4DModern.Core
