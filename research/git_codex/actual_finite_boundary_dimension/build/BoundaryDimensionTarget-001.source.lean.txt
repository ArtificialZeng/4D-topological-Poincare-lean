import BoundaryTransitionsMain
import Mathlib.Topology.MetricSpace.HausdorffDimension
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteBoundaryDimension
open Set MeasureTheory
open ActualFiniteRegularBoundaryAtlas ActualFiniteBoundaryTransitions
/-- Coordinate-independent dimension on EVERY subset of the true original
boundary-chart overlap. No convexity or measurability premise. -/
def boundaryDimensionTarget : Prop :=
  boundaryTransitionsTarget ∧
  ∀ (n : ℕ) (sign : Fin n → Bool) (C D : RegularChart sign)
    [Nonempty C.domain] [Nonempty D.domain] (S : Set E), S ⊆ overlap C D →
      dimH (coordChange C D '' S) = dimH S
end Poincare4D.ActualFiniteBoundaryDimension
