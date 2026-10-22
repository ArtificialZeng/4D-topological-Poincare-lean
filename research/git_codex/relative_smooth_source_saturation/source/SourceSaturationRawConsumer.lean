import SourceSaturationMain

noncomputable section
set_option autoImplicit false
open Set Function Metric
open scoped ContDiff
namespace Poincare4D.NativeInteriorWorkingRegion

/-- Literal expanded frozen source-saturation proposition. -/
theorem exact_raw_source_saturation :
  ∀ R : ℝ, 1 < R → ∃ σ : ℂ → ℂ,
    ContDiff ℝ ∞ σ ∧ Continuous σ ∧
    (∀ z : ℂ, ‖σ z‖ < R) ∧
    ∃ ε : ℝ, 0 < ε ∧ EqOn σ id (ball (0 : ℂ) (1 + ε)) ∧
      (∀ z : ℂ, 1 < ‖z‖ → 1 < ‖σ z‖) :=
  sourceSaturationTarget_holds

#print axioms exact_raw_source_saturation
end Poincare4D.NativeInteriorWorkingRegion
