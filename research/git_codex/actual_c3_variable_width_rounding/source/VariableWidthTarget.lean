import SupportedMain
import CreaseRankMain

/-! Varying the radius, rather than mixing a smooth function with max, removes
all corners at positive width. Zero width keeps the exact original map. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3VariableWidth
open Set Topology Function unitInterval
open scoped ContDiff
open ActualC3SmoothCrease (smoothCrease creaseMap)
open ActualC3SupportedRounding (eps chi K)
open ActualC3NegativeNativeReadout (negativePhysical)

def smoothMax (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then smoothCrease p.1 p.2 else max p.2 0

def width (s : I) (t : ℝ) : ℝ := (s:ℝ) * eps * chi t

def H (p : I × (ℝ × ℝ)) : ℂ × ℂ :=
  creaseMap (fun q => smoothMax (width p.1 p.2.1,q)) p.2

def variableWidthScalarTarget : Prop :=
  Continuous smoothMax ∧
  (∀ q, smoothMax (0,q) = max q 0) ∧
  (∀ e q, max e 0 ≤ |q| → smoothMax (e,q) = max q 0) ∧
  (∀ e q, |smoothMax (e,q) - max q 0| ≤ 2 * max e 0) ∧
  (∀ e q, |smoothMax (e,q)| ≤ |q|) ∧
  (∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ ∞ smoothMax p)

def variableWidthRoundingTarget : Prop :=
  Continuous H ∧
  (∀ x, H (0,x) = negativePhysical x) ∧
  (∀ (s : I) x, x ∉ K → H (s,x) = negativePhysical x) ∧
  (∀ (s : I) t q, |smoothMax (width s t,q)| ≤ |q|) ∧
  (∀ x : ℝ × ℝ, 5/64 < x.1 → x.1 < 11/64 →
    ContDiffAt ℝ ∞ (fun y => H (1,y)) x ∧
    DifferentiableAt ℝ (fun y => H (1,y)) x ∧
    Injective (fderiv ℝ (fun y => H (1,y)) x))

end Poincare4D.ActualC3VariableWidth
#print Poincare4D.ActualC3VariableWidth.variableWidthScalarTarget
#print Poincare4D.ActualC3VariableWidth.variableWidthRoundingTarget
