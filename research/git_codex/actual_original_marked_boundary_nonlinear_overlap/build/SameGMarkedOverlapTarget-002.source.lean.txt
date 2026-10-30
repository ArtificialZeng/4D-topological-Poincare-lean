import OriginalBoundaryPlacementConsumer
import SameFamilySubcoreTubeCore
import SameGInjectiveLocalChart

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap
open Set Function Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalResidualNormalTubes ActualOriginalSameCapBoundaryFrame
open ActualMarkedComparisonPhysicalRoom ActualOriginalMarkedBoundaryIsolation
open ActualOriginalMarkedBoundaryPlacement

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- A field-for-field adapter of the SAME supplied G free family. No factory. -/
def sameGDiskFamily (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P) : FullDiskNormalFamily cap disk where
  base := G.jets.free.Omega
  base_open := G.jets.free.open_Omega
  source_contains := G.jets.free.source_sub
  base_rank := G.jets.free.source_rank
  base_interior := G.jets.free.source_interior
  frame := G.jets.free.v
  frame_smooth := G.jets.free.frame_smooth
  radius := G.jets.free.rho
  radius_pos := G.jets.free.rho_pos
  H := G.jets.free.H
  smooth_on := G.jets.free.smooth
  zero := G.jets.free.zero
  jet := G.jets.free.jets
  full_rank := G.jets.free.rank

/-- Actual nonlinear full-map coordinates. The source base may drift away from
zero; no fibre-preserving or realized-cut frontier identity is imposed. -/
structure SameGMarkedOverlap (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X) where
  tube : SubcoreTube (sameGDiskFamily cap P G) (sphere (0:ℂ) 1) U
  chart : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞
  chart_source : chart.source=tube.base ×ˢ ball (0:ℂ) tube.radius
  chart_target : chart.target=G.H '' (tube.base ×ˢ ball (0:ℂ) tube.radius)
  chart_map : (chart : (ℂ × ℂ) → X)=G.H
  placed : PlacedMarkedBoundary cap g C c β a S R U
  annulus_in_base : markedBoundaryAnnulus placed.placed.child.delta ⊆ tube.base
  marked_in_chart : MapsTo (markedBoundaryPhysical c β)
    (markedBoundaryAnnulus placed.placed.child.delta ×ˢ ball (0:ℂ) placed.placed.child.radius)
    chart.target
  coordinates : PartialDiffeomorph ICoord ICoord (ℂ × ℂ) (ℂ × ℂ) ∞
  coordinates_formula : ∀ p, coordinates p=chart.symm (markedBoundaryPhysical c β p)
  coordinates_source : markedBoundaryAnnulus placed.placed.child.delta ×ˢ
    ball (0:ℂ) placed.placed.child.radius ⊆ coordinates.source
  coordinates_in_tube : MapsTo coordinates
    (markedBoundaryAnnulus placed.placed.child.delta ×ˢ ball (0:ℂ) placed.placed.child.radius)
    (tube.base ×ˢ ball (0:ℂ) tube.radius)
  physical : ∀ p∈markedBoundaryAnnulus placed.placed.child.delta ×ˢ
    ball (0:ℂ) placed.placed.child.radius, G.H (coordinates p)=markedBoundaryPhysical c β p
  zero : ∀ z∈markedBoundaryAnnulus placed.placed.child.delta, coordinates (z,0)=(z,0)

def sameGMarkedOverlapTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (_hfree : G.jets.free.H=G.H)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S)
    (U : Set X) (_hU : IsOpen U) (_hcircle : cap '' sphere (0:ℂ) 1 ⊆ U),
    Nonempty (SameGMarkedOverlap cap g C P G c β a S R U)

end Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap
#print axioms Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGMarkedOverlapTarget
