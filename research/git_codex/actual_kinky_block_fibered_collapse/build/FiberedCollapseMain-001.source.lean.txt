import FiberedCollapseMark
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualKinkyBlockFiberedCollapse

theorem actualFiberedCollapseTarget_holds : actualFiberedCollapseTarget := by
  intro n sign
  exact ⟨fiberProjection sign, collapse sign, fiberProjection_core sign,
    collapse_zero sign, collapse_one sign, collapse_core sign, collapse_fiber sign,
    fiberProjection_boundary sign, collapse_ray sign, collapse_correctedMark sign⟩

end Poincare4D.ActualKinkyBlockFiberedCollapse
#print axioms Poincare4D.ActualKinkyBlockFiberedCollapse.actualFiberedCollapseTarget_holds
