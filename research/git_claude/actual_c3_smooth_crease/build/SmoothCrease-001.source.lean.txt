import SmoothCreaseTarget

/-! # CL-RESUME-C3-SMOOTH-CREASE: the proof

1. **`smoothCrease`.** It is the identity times `smoothTransition` composed with an affine map, so it is `C^∞`. The
   two regimes come from `smoothTransition.zero_of_nonpos` / `one_of_one_le`. Both bounds come from
   `0 ≤ smoothTransition ≤ 1`.
2. **`creaseMap`.**
   - With `β = max · 0` it is root's ORIGINAL `negativePhysical`, branch by branch.
   - With `β = smoothCrease ε` it only evaluates `β` at `q = x.2 - 1/8`, where `smoothCrease ε q = max q 0` once
     `ε ≤ |q|`.
   - Smoothness: `Circle.exp θ = Complex.exp (θ I)` is `C^∞` in `θ`, and the real scalars are `C^∞`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3SmoothCrease
open Set Metric Topology
open scoped ContDiff
open ActualC3NegativeNativeReadout (negativePhysical)

theorem smoothCrease_contDiff (eps : ℝ) : ContDiff ℝ ∞ (smoothCrease eps) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _))

theorem smoothCrease_left {eps q : ℝ} (he : 0 < eps) (hq : q ≤ -eps) : smoothCrease eps q = 0 := by
  have h : (q + eps) / (2 * eps) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp only [smoothCrease, Real.smoothTransition.zero_of_nonpos h, mul_zero]

theorem smoothCrease_right {eps q : ℝ} (he : 0 < eps) (hq : eps ≤ q) : smoothCrease eps q = q := by
  have h : 1 ≤ (q + eps) / (2 * eps) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  simp only [smoothCrease, Real.smoothTransition.one_of_one_le h, mul_one]

theorem smoothCrease_eq_max {eps q : ℝ} (he : 0 < eps) (hq : eps ≤ |q|) : smoothCrease eps q = max q 0 := by
  rcases le_total 0 q with h0 | h0
  · rw [abs_of_nonneg h0] at hq
    rw [smoothCrease_right he hq, max_eq_left h0]
  · rw [abs_of_nonpos h0] at hq
    rw [smoothCrease_left he (by linarith), max_eq_right h0]

theorem abs_smoothCrease_le (eps q : ℝ) : |smoothCrease eps q| ≤ |q| := by
  rw [smoothCrease, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg q) (Real.smoothTransition.le_one _)

theorem abs_sub_smoothCrease_le (eps q : ℝ) : |q - smoothCrease eps q| ≤ |q| := by
  have hs0 := Real.smoothTransition.nonneg ((q + eps) / (2 * eps))
  have hs1 := Real.smoothTransition.le_one ((q + eps) / (2 * eps))
  have he : q - smoothCrease eps q = q * (1 - Real.smoothTransition ((q + eps) / (2 * eps))) := by
    rw [smoothCrease]; ring
  rw [he, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - Real.smoothTransition ((q + eps) / (2 * eps)) by linarith)]
  exact mul_le_of_le_one_right (abs_nonneg q) (by linarith)

theorem smoothCreaseTarget_holds : smoothCreaseTarget := by
  refine ⟨fun eps he => ⟨smoothCrease_contDiff eps, fun q hq => smoothCrease_left he hq,
    fun q hq => smoothCrease_right he hq, fun q hq => smoothCrease_eq_max he hq,
    abs_smoothCrease_le eps, abs_sub_smoothCrease_le eps⟩, by norm_num, ?_, ?_⟩
  · exact smoothCrease_left (by norm_num) (by norm_num)
  · exact smoothCrease_right (by norm_num) (by norm_num)

/-- `creaseMap` only reads `β` at `x.2 - 1/8`. -/
theorem creaseMap_congr {β γ : ℝ → ℝ} (x : ℝ × ℝ) (h : β (x.2 - 1/8) = γ (x.2 - 1/8)) :
    creaseMap β x = creaseMap γ x := by
  simp only [creaseMap, h]

/-- **The ORIGINAL readout is the crease map of `max · 0`**, at every point. -/
theorem creaseMap_max (x : ℝ × ℝ) : creaseMap (fun q => max q 0) x = negativePhysical x := by
  by_cases h : x.2 ≤ 1/8
  · have hm : max (x.2 - 1/8) 0 = 0 := max_eq_right (by linarith)
    have ha : 3 * Real.pi / 2 + (x.2 - 1/8 - 0) = 3 * Real.pi / 2 + x.2 - 1/8 := by ring
    simp only [creaseMap, negativePhysical, h, ↓reduceIte, hm, ha, mul_zero, add_zero]
  · have hm : max (x.2 - 1/8) 0 = x.2 - 1/8 := max_eq_left (by linarith)
    have ha : 3 * Real.pi / 2 + (x.2 - 1/8 - (x.2 - 1/8)) = 3 * Real.pi / 2 := by ring
    simp only [creaseMap, negativePhysical, h, ↓reduceIte, hm, ha]

theorem creaseMap_smooth_eq (eps : ℝ) (he : 0 < eps) (x : ℝ × ℝ) (hx : eps ≤ |x.2 - 1/8|) :
    creaseMap (smoothCrease eps) x = negativePhysical x :=
  (creaseMap_congr x (smoothCrease_eq_max he hx)).trans (creaseMap_max x)

theorem creaseMap_contDiff (eps : ℝ) : ContDiff ℝ ∞ (creaseMap (smoothCrease eps)) := by
  have hq : ContDiff ℝ ∞ (fun x : ℝ × ℝ => x.2 - 1/8) := contDiff_snd.sub contDiff_const
  have hβ : ContDiff ℝ ∞ (fun x : ℝ × ℝ => smoothCrease eps (x.2 - 1/8)) := (smoothCrease_contDiff eps).comp hq
  have hθ : ContDiff ℝ ∞ (fun x : ℝ × ℝ => 3 * Real.pi / 2 + (x.2 - 1/8 - smoothCrease eps (x.2 - 1/8))) :=
    contDiff_const.add (hq.sub hβ)
  have hu : ContDiff ℝ ∞ (fun x : ℝ × ℝ =>
      ((Circle.exp (3 * Real.pi / 2 + (x.2 - 1/8 - smoothCrease eps (x.2 - 1/8)))) : ℂ)) := by
    simp only [Circle.coe_exp]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const)
  have ha : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (1 - x.1) / 8) := (contDiff_const.sub contDiff_fst).div_const _
  have hb : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (1 - x.1) / 8 + (1 + x.1) * smoothCrease eps (x.2 - 1/8)) :=
    ha.add ((contDiff_const.add contDiff_fst).mul hβ)
  exact (ha.smul hu).prodMk (hb.smul hu)

theorem creaseAgreementTarget_holds : creaseAgreementTarget :=
  ⟨creaseMap_max, creaseMap_smooth_eq, fun eps _ => creaseMap_contDiff eps⟩

/-- **The frozen full target holds.** -/
theorem smoothCreaseFullTarget_holds : smoothCreaseFullTarget :=
  ⟨smoothCreaseTarget_holds, creaseAgreementTarget_holds⟩

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem smoothCreaseFull_exact : smoothCreaseFullTarget := smoothCreaseFullExactRaw smoothCreaseFullTarget_holds

end Poincare4D.ActualC3SmoothCrease
#print axioms Poincare4D.ActualC3SmoothCrease.smoothCreaseFullTarget_holds
