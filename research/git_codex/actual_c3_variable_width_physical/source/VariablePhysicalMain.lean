import VariablePhysicalCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3VariableWidthPhysical
open Set Topology Function unitInterval
open scoped ContDiff
open ActualC3VariableWidth (smoothMax width H variableWidthRoundingTarget)
open ActualC3SupportedRounding (eps chi K)
open ActualC3NegativeNativeReadout (negativePhysical)


theorem variableWidthRoundingTarget_holds : variableWidthRoundingTarget :=
  ⟨continuous_H, H_zero, H_outside,
    fun s t q => ActualC3VariableWidth.smoothMax_bound (width s t) q, H_one_regular⟩

theorem physicalRawTarget_holds : physicalRawTarget := variableWidthRoundingTarget_holds

/-- Literal consumer of root's original physical H and target; no new hypothesis. -/
theorem variableWidthRounding_raw :
  Continuous H ∧
  (∀ x, H (0,x) = negativePhysical x) ∧
  (∀ (s : I) x, x ∉ K → H (s,x) = negativePhysical x) ∧
  (∀ (s : I) t q, |smoothMax (width s t,q)| ≤ |q|) ∧
  (∀ x : ℝ × ℝ, 5/64 < x.1 → x.1 < 11/64 →
    ContDiffAt ℝ ∞ (fun y => H (1,y)) x ∧
    DifferentiableAt ℝ (fun y => H (1,y)) x ∧
    Injective (fderiv ℝ (fun y => H (1,y)) x)) := variableWidthRoundingTarget_holds

/-- Concrete central witness, on the same variable-width physical map. -/
theorem center_regular :
    ContDiffAt ℝ ∞ (fun y => H (1,y)) (1/8,1/8) ∧
    DifferentiableAt ℝ (fun y => H (1,y)) (1/8,1/8) ∧
    Injective (fderiv ℝ (fun y => H (1,y)) (1/8,1/8)) :=
  H_one_regular (1/8,1/8) (by norm_num) (by norm_num)

end Poincare4D.ActualC3VariableWidthPhysical
#print axioms Poincare4D.ActualC3VariableWidthPhysical.variableWidthRoundingTarget_holds
#print axioms Poincare4D.ActualC3VariableWidthPhysical.variableWidthRounding_raw
#print axioms Poincare4D.ActualC3VariableWidthPhysical.center_regular
