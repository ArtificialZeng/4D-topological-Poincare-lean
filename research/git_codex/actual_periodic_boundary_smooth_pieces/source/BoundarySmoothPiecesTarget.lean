import Poincare4D.BoundaryPeriodicFamily
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Basic

/-! Smooth extensions on a finite closed convex cover of the FULL original
local boundary family, and the actual outside branch. No corner rounding or
PS transversality is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPeriodicBoundarySmoothPieces
open Set Topology
open scoped ContDiff
open GlobalSelfPlumbing
abbrev Coordinates := BoundaryPeriodicLocal.Coordinates
abbrev Piece := Fin 3 × Fin 3 × Bool

def localPhysical (negative : Bool) (p : Coordinates) : Ambient :=
  BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative p)

def outsidePhysical (negative : Bool) (p : Coordinates) : Ambient :=
  (BoundaryPeriodicOutside.gamma p.1 p.2.1,
    normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative p.1 p.2.1 p.2.2) : Plane))

def periodicBoundarySmoothPiecesTarget : Prop :=
  ∀ negative : Bool,
    (∃ (S : Piece → Set Coordinates) (F : Piece → Coordinates → Ambient),
      (∀ k, IsClosed (S k) ∧ Convex ℝ (S k) ∧ ContDiff ℝ ∞ (F k) ∧
        EqOn (F k) (localPhysical negative) (S k)) ∧
      (⋃ k, S k) = univ) ∧
    ContDiff ℝ ∞ (outsidePhysical negative)
end Poincare4D.ActualPeriodicBoundarySmoothPieces
