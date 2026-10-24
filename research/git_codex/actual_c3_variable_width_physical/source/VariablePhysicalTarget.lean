import VariableWidthScalar
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3VariableWidthPhysical
open Set Topology Function unitInterval
open scoped ContDiff
open ActualC3VariableWidth (smoothMax width H variableWidthRoundingTarget)
open ActualC3SupportedRounding (eps chi K)
open ActualC3NegativeNativeReadout (negativePhysical)

/-- Literal original target, frozen before proof; no native or full-disk claims. -/
def physicalRawTarget : Prop :=
  Continuous H ∧
  (∀ x, H (0,x) = negativePhysical x) ∧
  (∀ (s : I) x, x ∉ K → H (s,x) = negativePhysical x) ∧
  (∀ (s : I) t q, |smoothMax (width s t,q)| ≤ |q|) ∧
  (∀ x : ℝ × ℝ, 5/64 < x.1 → x.1 < 11/64 →
    ContDiffAt ℝ ∞ (fun y => H (1,y)) x ∧
    DifferentiableAt ℝ (fun y => H (1,y)) x ∧
    Injective (fderiv ℝ (fun y => H (1,y)) x))

lemma physicalRawTarget_eq : physicalRawTarget = variableWidthRoundingTarget := rfl

end Poincare4D.ActualC3VariableWidthPhysical
#print Poincare4D.ActualC3VariableWidthPhysical.physicalRawTarget
