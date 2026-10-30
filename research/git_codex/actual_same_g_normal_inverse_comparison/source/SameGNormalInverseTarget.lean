import SameGAnnularJetCore
import NormalDiskRoundTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGNormalInverseComparison
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualSameGAnnularJetRoom

/-- Actual unshifted marked coordinates of the SAME G. -/
def markedInverseCoordinates {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap : ℂ → X} {P : IsolatedDoublePointPacket cap disk}
    (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (p : ℂ × ℂ) : ℂ × ℂ :=
  ((c.symm.toPartialEquiv (G.H p)).1,(c.symm.toPartialEquiv (G.H p)).2-β)

/-- The SAME actual normal loop equals the inverse of the SAME forward normal
comparison. It evaluates the actual obstruction reading; it does not set that
loop, its integer, or any prescribed framing obstruction to zero. -/
def actualSameGNormalInverseTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (M : MarkedBoundaryFrame cap c β)
    (D : NormalizedMarkedComparison cap P G c β M),
      (∀ (θ : Circle) (w : ℂ),normalBlock Dov.coordinates (θ:ℂ) w=(D.transition θ).symm w) ∧
      (∀ θ : Circle,normalBlock Dov.coordinates (θ:ℂ) 1=(D.reading θ).val)

end Poincare4D.ActualSameGNormalInverseComparison
#print axioms Poincare4D.ActualSameGNormalInverseComparison.actualSameGNormalInverseTarget
