import SameGNormalDiskMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGInverseNormalDiskControl
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGNormalDiskRounding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

/-- A genuine uniform input disk for the literal original inverse normal
operators; no norm bound or successful inverse is assumed as input. -/
structure InverseNormalDiskControl
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U) (rho : ℝ) where
  radius : ℝ
  radius_pos : 0<radius
  inverse_into : ∀ (theta : Circle) (w : ℂ), w∈closedBall (0:ℂ) radius →
    (circleNormalBlock Dov theta).inverse w∈closedBall (0:ℂ) rho
  left_inverse : ∀ (theta : Circle) (w : ℂ),
    circleNormalBlock Dov theta ((circleNormalBlock Dov theta).inverse w)=w
  right_inverse : ∀ (theta : Circle) (w : ℂ),
    (circleNormalBlock Dov theta).inverse (circleNormalBlock Dov theta w)=w
  joint_inverse : Continuous (fun p : Circle × ℂ => (circleNormalBlock Dov p.1).inverse p.2)

def inverseNormalDiskControlTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U) (rho : ℝ), 0<rho →
    Nonempty (InverseNormalDiskControl Dov rho)

end Poincare4D.ActualSameGInverseNormalDiskControl
