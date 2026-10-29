import OriginalMarkedComparisonMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCanonicalBoundaryJet
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame

/-- Genuine geometric leaf: boundary-fixed normalization preserves the whole
vertical derivative of the actual marked-coordinate maps. No old-free-map
identity or pre-existing derivative equality is an input. -/
def canonicalBoundaryJetTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G G' : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (_M : MarkedBoundaryFrame cap c β)
    (_hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source)
    (_hfront : ∀ z∈frontier disk, ∀ w : ℂ, G'.H (z,w)=G.H (z,w)),
    ∀ u : Circle,
      (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G'.H p)) ((u:ℂ),0)).comp
        (ContinuousLinearMap.inr ℝ ℂ ℂ) =
      (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0)).comp
        (ContinuousLinearMap.inr ℝ ℂ ℂ)

/-- The actual already-produced G' loop is the old-map marked normal operator;
this does NOT identify any old free frame or assert zero winding. -/
def canonicalBoundaryOperatorTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G G' : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (M : MarkedBoundaryFrame cap c β)
    (_hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source)
    (_hfront : ∀ z∈frontier disk, ∀ w : ℂ, G'.H (z,w)=G.H (z,w))
    (D : NormalizedMarkedComparison cap P G' c β M),
    ∀ (u : Circle) (w : ℂ), D.transition u w =
      (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) (0,w)).2

end Poincare4D.ActualOriginalCanonicalBoundaryJet
#print axioms Poincare4D.ActualOriginalCanonicalBoundaryJet.canonicalBoundaryJetTarget
#print axioms Poincare4D.ActualOriginalCanonicalBoundaryJet.canonicalBoundaryOperatorTarget
