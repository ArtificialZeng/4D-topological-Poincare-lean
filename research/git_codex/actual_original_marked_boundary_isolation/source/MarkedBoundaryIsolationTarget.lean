import OriginalMarkedBoundarySolidTorusMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryIsolation
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalSameCapBoundaryFrame
open ActualOriginalBoundarySelfCleaning ActualMarkedComparisonPhysicalRoom

/-- The WHOLE distant actual cap source and WHOLE actual opposing source image. -/
def actualBoundaryObstacle {X : Type} (cap g : ℂ → X) (C : Set ℂ) (δ : ℝ) : Set X :=
  (cap '' (disk \ markedBoundaryAnnulus (δ/2))) ∪ (g '' C)

/-- Exact first geometric leaf. Original application must supply true cleanliness,
continuity and opposing-boundary avoidance from the already retained witnesses. -/
def boundaryObstacleTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (cap g : ℂ → X)
    (C : Set ℂ) (δ : ℝ) (_hδ : 0<δ)
    (_hcap : ContinuousOn cap disk) (_hg : ContinuousOn g C) (_hC : IsCompact C)
    (_hclean : BoundarySelfClean cap)
    (_hcircle : Disjoint (cap '' sphere (0:ℂ) 1) (g '' C)),
    IsCompact (actualBoundaryObstacle cap g C δ) ∧
      Disjoint (cap '' sphere (0:ℂ) 1) (actualBoundaryObstacle cap g C δ)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Strictly smaller child of the SAME chosen literal marking, cleared of both
entire actual obstacles, recognizing the WHOLE original cap source by its zero axis. -/
structure MarkedBoundaryRefinement (cap g : ℂ → X) (C : Set ℂ)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a) where
  child : MarkedBoundarySolidTorus cap c β a
  delta_lt : child.delta<S.delta/2
  radius_lt : child.radius<S.radius
  whole_product_clear : ∀ p∈markedBoundaryAnnulus child.delta ×ˢ ball (0:ℂ) child.radius,
    markedBoundaryPhysical c β p∉actualBoundaryObstacle cap g C S.delta
  whole_cap_recognition : ∀ p∈markedBoundaryAnnulus child.delta ×ˢ ball (0:ℂ) child.radius,
    ∀ x∈disk, markedBoundaryPhysical c β p=cap x ↔ p.2=0 ∧ p.1=x
  closed_clear : Disjoint (range (markedBoundaryClosedMap c β child.radius))
    (actualBoundaryObstacle cap g C S.delta)

/-- FULL generic geometric target. The compact-obstacle leaf alone is not a proof of this. -/
def markedBoundaryRefinementTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (_hcap : ContinuousOn cap disk) (_hg : ContinuousOn g C) (_hC : IsCompact C)
    (_hclean : BoundarySelfClean cap)
    (_hcircle : Disjoint (cap '' sphere (0:ℂ) 1) (g '' C))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a),
    Nonempty (MarkedBoundaryRefinement cap g C c β a S)

end Poincare4D.ActualOriginalMarkedBoundaryIsolation
#print axioms Poincare4D.ActualOriginalMarkedBoundaryIsolation.boundaryObstacleTarget
#print axioms Poincare4D.ActualOriginalMarkedBoundaryIsolation.markedBoundaryRefinementTarget
