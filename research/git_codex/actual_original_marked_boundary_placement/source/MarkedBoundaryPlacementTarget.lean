import OriginalBoundaryIsolationConsumer

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryPlacement
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalSameCapBoundaryFrame
open ActualMarkedComparisonPhysicalRoom ActualOriginalMarkedBoundaryIsolation

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Preserve the caller's SAME old S AND already supplied isolation R, choosing
only a strictly smaller actual mark with all inherited recognition/separation. -/
structure PlacedMarkedBoundary (cap g : ℂ → X) (C : Set ℂ)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (O : Set X) where
  placed : MarkedBoundaryRefinement cap g C c β a S
  delta_lt : placed.child.delta<R.child.delta/2
  radius_lt : placed.child.radius<R.child.radius
  product_in_open : MapsTo (markedBoundaryPhysical c β)
    (markedBoundaryAnnulus placed.child.delta ×ˢ ball (0:ℂ) placed.child.radius) O
  closed_in_open : range (markedBoundaryClosedMap c β placed.child.radius) ⊆ O

/-- Precise standard caller-open placement contract. Original application must
supply SAME old SDR U openness and cap-circle containment internally. -/
def markedBoundaryPlacementTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S)
    (O : Set X) (_hO : IsOpen O) (_hcircle : cap '' sphere (0:ℂ) 1 ⊆ O),
    Nonempty (PlacedMarkedBoundary cap g C c β a S R O)

end Poincare4D.ActualOriginalMarkedBoundaryPlacement
#print axioms Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget
