import SeamTransitionCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3SeamSourceTransition
open Set Function Topology
open scoped ContDiff
open ActualC3OutsideSeamSource
open FiniteKinkPorts (outerRadius)

/-- Exact two-sided source-coordinate compatibility away from depth zero.
No natural-complex-coordinate smoothness at the seam is asserted. -/
theorem seamTransitionTarget_holds : seamTransitionTarget := by
  intro m
  refine ⟨fun x hx => inverse_source m hx, ?_, ?_⟩
  · intro z h0 h1 hz
    exact ⟨inverse_mem m h0 h1 hz, source_inverse m hz⟩
  · intro x hx hx0
    exact ⟨source_contDiffAt m hx0,
      (source_contDiffAt m hx0).differentiableAt (by simp),
      source_derivative_injective m hx hx0,
      inverse_contDiffAt m hx hx0,
      (inverse_contDiffAt m hx hx0).differentiableAt (by simp),
      inverse_derivative_injective m hx hx0⟩

/-- Literal raw consumer of the frozen specification. -/
theorem seamTransition_raw :
    ∀ m : ℕ,
      (∀ x ∈ sourceBox, inverseMap m (sourceMap m x) = x) ∧
      (∀ z : ℂ, outerRadius m - 1 / 64 < ‖z‖ → ‖z‖ < (9 / 8) * outerRadius m →
        z.im < 0 → inverseMap m z ∈ sourceBox ∧ sourceMap m (inverseMap m z) = z) ∧
      (∀ x : ℝ × ℝ, x ∈ sourceBox → x.1 ≠ 0 →
        ContDiffAt ℝ ∞ (sourceMap m) x ∧
        DifferentiableAt ℝ (sourceMap m) x ∧
        Injective (fderiv ℝ (sourceMap m) x) ∧
        ContDiffAt ℝ ∞ (inverseMap m) (sourceMap m x) ∧
        DifferentiableAt ℝ (inverseMap m) (sourceMap m x) ∧
        Injective (fderiv ℝ (inverseMap m) (sourceMap m x))) :=
  seamTransitionTarget_holds

/-- Both strict sides actually occur in the original chart source. -/
theorem strict_side_witnesses :
    ((-(1 / 128), 3 / 4) : ℝ × ℝ) ∈ sourceBox ∧
    (((-(1 / 128), 3 / 4) : ℝ × ℝ).1 ≠ 0) ∧
    (((1 / 128), 3 / 4) : ℝ × ℝ) ∈ sourceBox ∧
    ((((1 / 128), 3 / 4) : ℝ × ℝ).1 ≠ 0) := by
  norm_num [sourceBox, Set.mem_prod, Set.mem_Ioo]

end Poincare4D.ActualC3SeamSourceTransition

#print axioms Poincare4D.ActualC3SeamSourceTransition.seamTransitionTarget_holds
#print axioms Poincare4D.ActualC3SeamSourceTransition.seamTransition_raw
#print axioms Poincare4D.ActualC3SeamSourceTransition.strict_side_witnesses
