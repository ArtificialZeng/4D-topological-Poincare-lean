import BoundaryPieceRadial
import Poincare4D.BoundaryPeriodicOutsideInverse

/-! Regularity of the SAME original outside physical map, on the explicit
strip containing every already selected periodic transverse parameter.
No shrink or change to any original radius; includes both endpoints. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOutsideStripImmersion
open Set ActualPeriodicBoundarySmoothPieces

def outsideStripImmersionTarget : Prop :=
  ∀ (negative : Bool) (p : Coordinates), p.1 ∈ Icc 0 1 →
    |p.2.1| ≤ BoundaryPeriodicLocal.gap / 2 →
    Function.Injective (fderiv ℝ (outsidePhysical negative) p)

end Poincare4D.ActualOutsideStripImmersion
