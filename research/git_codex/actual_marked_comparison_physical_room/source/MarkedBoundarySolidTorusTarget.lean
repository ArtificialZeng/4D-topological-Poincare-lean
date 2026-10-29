import MarkedComparisonRoomTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMarkedComparisonPhysicalRoom
open Set Metric Function Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion

/-- The phase-free actual annulus around the whole unit circle. -/
def markedBoundaryAnnulus (δ : ℝ) : Set ℂ := thickening δ (sphere (0:ℂ) 1)

/-- The exact marked source parameters; no reparametrization is chosen. -/
def markedBoundaryTranslation (β : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (p.1,β+p.2)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def markedBoundaryPhysical (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (β : ℂ) (p : ℂ × ℂ) : X := c.toPartialEquiv (markedBoundaryTranslation β p)

def markedBoundaryClosedMap (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (β : ℂ) (r : ℝ) (p : Circle × closedBall (0:ℂ) (r/2)) : X :=
  c.toPartialEquiv ((p.1:ℂ),β+(p.2:ℂ))

/-- Entire open marked collar and genuine closed solid-torus parametrization in the SAME chart. -/
structure MarkedBoundarySolidTorus (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ) where
  delta : ℝ
  delta_pos : 0<delta
  delta_lt : delta<a
  radius : ℝ
  radius_pos : 0<radius
  source_valid : MapsTo (markedBoundaryTranslation β)
    (markedBoundaryAnnulus delta ×ˢ ball (0:ℂ) radius) c.source
  smooth : ContMDiffOn (IPlane.prod IPlane) JFour ∞ (markedBoundaryPhysical c β)
    (markedBoundaryAnnulus delta ×ˢ ball (0:ℂ) radius)
  local_diffeomorphism : ∀ p∈markedBoundaryAnnulus delta ×ˢ ball (0:ℂ) radius,
    IsLocalDiffeomorphAt (IPlane.prod IPlane) JFour ∞ (markedBoundaryPhysical c β) p
  open_embedding : IsOpenEmbedding (fun p : markedBoundaryAnnulus delta ×ˢ ball (0:ℂ) radius =>
    markedBoundaryPhysical c β p.val)
  zero : ∀ z∈markedBoundaryAnnulus delta, markedBoundaryPhysical c β (z,0)=cap z
  closed_source_valid : ∀ p : Circle × closedBall (0:ℂ) (radius/2),
    ((p.1:ℂ),β+(p.2:ℂ))∈c.source
  closed_embedding : IsClosedEmbedding (markedBoundaryClosedMap c β radius)
  compact_range : IsCompact (range (markedBoundaryClosedMap c β radius))

/-- Generic actual chart/source inputs only; no successful embedding, collar, extension or framing input. -/
def markedBoundarySolidTorusTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (β : ℂ) (a : ℝ) (_ha : 0<a)
    (_hcol : ∀ z : ℂ, |‖z‖-1|<a → cap z=c.toPartialEquiv (z,β))
    (_hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source),
    Nonempty (MarkedBoundarySolidTorus cap c β a)

end Poincare4D.ActualMarkedComparisonPhysicalRoom
#print axioms Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget
