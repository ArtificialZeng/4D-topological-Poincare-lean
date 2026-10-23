import BoundarySmoothPiecesMain
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Derivative rank of the exact original full boundary-family extensions.
No global differentiability across the corners or preferred framing is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPieceImmersion
open ActualPeriodicBoundarySmoothPieces

def boundaryPieceImmersionTarget : Prop :=
  ∀ (negative : Bool) (k : Piece) (p : Coordinates),
    p ∈ cell negative k → Function.Injective (fderiv ℝ (extension negative k) p)
end Poincare4D.ActualBoundaryPieceImmersion
