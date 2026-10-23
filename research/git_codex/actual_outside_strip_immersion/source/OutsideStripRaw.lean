import OutsideStripTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOutsideStripImmersion
open Set ActualPeriodicBoundarySmoothPieces

theorem exactRaw (h : outsideStripImmersionTarget) (negative : Bool)
    (p : Coordinates) (ht : p.1 ∈ Icc 0 1)
    (hu : |p.2.1| ≤ BoundaryPeriodicLocal.gap / 2) :
    Function.Injective (fderiv ℝ (outsidePhysical negative) p) := h negative p ht hu

end Poincare4D.ActualOutsideStripImmersion
