import BoundaryInverseTarget
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPieceInverses
theorem exactRaw (h : boundaryPieceInverseTarget) (hrel : relativeTransitionTarget) :
    boundaryPieceInverseTarget ∧ relativeTransitionTarget := ⟨h,hrel⟩
end Poincare4D.ActualBoundaryPieceInverses
