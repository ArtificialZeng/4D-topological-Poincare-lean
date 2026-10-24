import SeamHomeomorphMain
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3SeamSourceTransition
open Set Function Topology
open scoped ContDiff
open ActualC3OutsideSeamSource
open FiniteKinkPorts (outerRadius)

def inverseMap (m : ℕ) (z : ℂ) : ℝ × ℝ := (depth m ‖z‖,angle z)

/-- The actual mutual inverse identities and smooth immersive transition in BOTH
strict depth sides. No natural-complex smoothness at depth zero is asserted. -/
def seamTransitionTarget : Prop :=
  ∀ m : ℕ,
    (∀ x ∈ sourceBox, inverseMap m (sourceMap m x) = x) ∧
    (∀ z : ℂ, outerRadius m-1/64 < ‖z‖ → ‖z‖ < (9/8)*outerRadius m → z.im < 0 →
      inverseMap m z ∈ sourceBox ∧ sourceMap m (inverseMap m z) = z) ∧
    (∀ x : ℝ × ℝ, x ∈ sourceBox → x.1 ≠ 0 →
      ContDiffAt ℝ ∞ (sourceMap m) x ∧ DifferentiableAt ℝ (sourceMap m) x ∧
      Injective (fderiv ℝ (sourceMap m) x) ∧
      ContDiffAt ℝ ∞ (inverseMap m) (sourceMap m x) ∧
      DifferentiableAt ℝ (inverseMap m) (sourceMap m x) ∧
      Injective (fderiv ℝ (inverseMap m) (sourceMap m x)))

end Poincare4D.ActualC3SeamSourceTransition
#print Poincare4D.ActualC3SeamSourceTransition.seamTransitionTarget
