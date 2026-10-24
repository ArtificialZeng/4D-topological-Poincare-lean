import SupportedCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3SupportedRounding
open Set Topology unitInterval
open scoped ContDiff
open ActualC3SmoothCrease (smoothCrease creaseMap)
open ActualC3NegativeNativeReadout (negativePhysical)
open ActualC3NativeRadiusReadout (readoutRect)

theorem supportedRoundingTarget_holds : supportedRoundingTarget :=
  ⟨chi_contDiff, chi_contDiff.continuous, chi_bounds, chi_zero_outside,
    fun _ h0 h1 => chi_one h0 h1, isCompact_K, K_subset_readoutRect,
    center_mem_K, beta_bound, continuous_H, H_zero, H_eq_original_outside, H_one_core⟩

/-- Literal raw consumer, including continuity, compact support in the actual
readout rectangle, original-map equality, and the smaller regularized core. -/
theorem supportedRounding_raw :
  ContDiff ℝ ∞ chi ∧ Continuous chi ∧
  (∀ t, 0 ≤ chi t ∧ chi t ≤ 1) ∧
  (∀ t, t ≤ 5/64 ∨ 11/64 ≤ t → chi t = 0) ∧
  (∀ t, 6/64 ≤ t → t ≤ 10/64 → chi t = 1) ∧
  IsCompact K ∧ K ⊆ readoutRect ∧ ((1/8:ℝ),(1/8:ℝ)) ∈ K ∧
  (∀ (s : I) (t q : ℝ), |beta s t q| ≤ |q|) ∧
  Continuous H ∧
  (∀ x, H (0,x) = negativePhysical x) ∧
  (∀ (s : I) x, x ∉ K → H (s,x) = negativePhysical x) ∧
  (∀ x, 6/64 ≤ x.1 → x.1 ≤ 10/64 →
    H (1,x) = creaseMap (smoothCrease eps) x) := supportedRoundingTarget_holds

end Poincare4D.ActualC3SupportedRounding
#print axioms Poincare4D.ActualC3SupportedRounding.supportedRoundingTarget_holds
#print axioms Poincare4D.ActualC3SupportedRounding.supportedRounding_raw
