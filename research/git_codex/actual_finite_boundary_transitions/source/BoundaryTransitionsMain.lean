import BoundaryTransitionsPieces

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteBoundaryTransitions
open ActualFiniteRegularBoundaryAtlas

/-- All clauses of the frozen target, with the actual exhaustive boundary cover. -/
theorem boundaryTransitionsTarget_holds : boundaryTransitionsTarget := by
  refine ⟨regularBoundaryAtlasTarget_holds,?_⟩
  intro n sign C D _ _
  exact ⟨shared_point C D, coordChange_continuous C D, coordChange_mapsTo C D,
    fun _ hx => coordChange_inverse C D hx, inferInstance, refinement_closed C D,
    refinement_covers C D, refinement_smooth C D⟩

theorem exact_consumer : boundaryTransitionsTarget := exactRaw boundaryTransitionsTarget_holds

end Poincare4D.ActualFiniteBoundaryTransitions
