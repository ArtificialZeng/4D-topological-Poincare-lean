import BoundaryExtension
noncomputable section
set_option autoImplicit false
open Set Function Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWhitneyBoundaryExtension
open ActualWhitneyBoundaryFraming ActualWhitneyCircle ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualNormalQuotientBundle

theorem exact_raw_boundary_extension_consumer : rawBoundaryExtensionTarget := by
  intro X _ _ _ _
  exact boundaryExtensionObstructionTarget_holds

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

omit [T2Space X] in
theorem expanded_actual_boundary_extension_consumer
    (d : ℂ → X) (K : Set ℂ) (E : K ≃ₜ ClosedDisk)
    (e : Trivialization ℂ (π ℂ (NormalFiber d K)))
    (he : e.baseSet=univ) (hl : e.IsLinear ℝ)
    (σ : ActualBoundarySection d K E) :
    HasNonzeroExtension σ ↔
      ∃ c : C(Circle,{z : ℂ // z≠0}),
        (∀u, (c u).val=(e ⟨boundaryBase E u,σ.value u⟩).2) ∧ c.Nullhomotopic := by
  exact boundaryExtensionObstructionTarget_holds d K E e he hl σ
end Poincare4D.ActualWhitneyBoundaryExtension
#print axioms Poincare4D.ActualWhitneyBoundaryExtension.exact_raw_boundary_extension_consumer
#print axioms Poincare4D.ActualWhitneyBoundaryExtension.expanded_actual_boundary_extension_consumer
