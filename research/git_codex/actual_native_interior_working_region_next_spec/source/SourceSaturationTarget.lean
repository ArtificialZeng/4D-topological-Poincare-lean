import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
set_option autoImplicit false
open Set Function Metric
open scoped ContDiff
namespace Poincare4D.NativeInteriorWorkingRegion

/-- Minimal source extension primitive. It is NOT globally injective or proper;
only the original disk and all its open germs are fixed. -/
def sourceSaturationTarget : Prop :=
  ∀ R : ℝ, 1 < R → ∃ σ : ℂ → ℂ,
    ContDiff ℝ ∞ σ ∧ Continuous σ ∧
    (∀ z : ℂ, ‖σ z‖ < R) ∧
    ∃ ε : ℝ, 0 < ε ∧ EqOn σ id (ball (0 : ℂ) (1 + ε)) ∧
      (∀ z : ℂ, 1 < ‖z‖ → 1 < ‖σ z‖)

end Poincare4D.NativeInteriorWorkingRegion
