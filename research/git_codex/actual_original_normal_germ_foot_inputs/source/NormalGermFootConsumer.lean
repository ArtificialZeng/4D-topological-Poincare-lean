import NormalGermFootMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalNormalGermFootInputs
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualSameGAnnularJetRoom ActualSameGNormalInverseComparison

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c beta a}
  {R : MarkedBoundaryRefinement cap g C c beta a S} {U : Set X}

/-- Expanded real consumer: the map is the derivative applied to (0,1)
and the compact set is BOTH whole G.delta source feet at every original
representative, without successful germ or foot hypotheses. -/
theorem expanded_original_normal_germ_foot_consumer
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    {M : MarkedBoundaryFrame cap c beta}
    (D : NormalizedMarkedComparison cap P G c beta M) :
    ContDiffOn ℝ ∞ (fun z : ℂ => normalBlock Dov.coordinates z 1)
      (markedBoundaryAnnulus Dov.placed.placed.child.delta) ∧
    (∀ z∈markedBoundaryAnnulus Dov.placed.placed.child.delta,
      normalBlock Dov.coordinates z 1≠0) ∧
    (∀ theta : Circle,normalBlock Dov.coordinates (theta:ℂ) 1=(D.reading theta).val) ∧
    IsCompact (⋃ i : P.representatives,
      ((fun v : ℂ => i.val.val.1+v) '' closedBall (0:ℂ) G.delta) ∪
      ((fun v : ℂ => i.val.val.2+v) '' closedBall (0:ℂ) G.delta)) ∧
    (⋃ i : P.representatives,
      ((fun v : ℂ => i.val.val.1+v) '' closedBall (0:ℂ) G.delta) ∪
      ((fun v : ℂ => i.val.val.2+v) '' closedBall (0:ℂ) G.delta))⊆interior disk ∧
    Disjoint (⋃ i : P.representatives,
      ((fun v : ℂ => i.val.val.1+v) '' closedBall (0:ℂ) G.delta) ∪
      ((fun v : ℂ => i.val.val.2+v) '' closedBall (0:ℂ) G.delta)) (sphere (0:ℂ) 1) :=
  normalGermFootInputsTarget_holds X cap g C P G c beta a S R U Dov M D

end Poincare4D.ActualOriginalNormalGermFootInputs
#print axioms Poincare4D.ActualOriginalNormalGermFootInputs.expanded_original_normal_germ_foot_consumer
