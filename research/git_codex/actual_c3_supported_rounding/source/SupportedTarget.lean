import SmoothCrease

/-! Frozen exact supported continuous rounding of the ORIGINAL negative physical
map. The time transition zones are not claimed smooth. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3SupportedRounding
open Set Topology unitInterval
open scoped ContDiff
open ActualC3SmoothCrease (smoothCrease creaseMap)
open ActualC3NegativeNativeReadout (negativePhysical)
open ActualC3NativeRadiusReadout (readoutRect)

def eps : ℝ := 1/1024

def chi (t : ℝ) : ℝ :=
  Real.smoothTransition (64*t-5) * Real.smoothTransition (11-64*t)

def beta (s : I) (t q : ℝ) : ℝ :=
  (1-(s:ℝ)*chi t)*max q 0 + (s:ℝ)*chi t*smoothCrease eps q

def H (p : I × (ℝ × ℝ)) : ℂ × ℂ := creaseMap (beta p.1 p.2.1) p.2

def K : Set (ℝ × ℝ) :=
  {x | 5/64 ≤ x.1 ∧ x.1 ≤ 11/64 ∧ |x.2-1/8| ≤ eps}

def supportedRoundingTarget : Prop :=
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
    H (1,x) = creaseMap (smoothCrease eps) x)

theorem center_mem_K : ((1/8:ℝ),(1/8:ℝ)) ∈ K := by norm_num [K, eps]

end Poincare4D.ActualC3SupportedRounding
#print Poincare4D.ActualC3SupportedRounding.supportedRoundingTarget
