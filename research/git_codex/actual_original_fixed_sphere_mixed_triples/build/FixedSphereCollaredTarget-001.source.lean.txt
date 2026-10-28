import ControlledMixedTripleTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFixedSphereMixedTriples
open Set Function
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion


open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

/-- One fixed exact-radius sphere throughout transverse preparation and controlled mixed-triple removal. -/
def fixedSphereCollaredMixedTripleTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g d : ℂ → X), ContMDiff IPlane JFour ∞ g → ContMDiff IPlane JFour ∞ d →
    ∀ R : ℝ, 0<R →
    let K : Set ℂ := Metric.closedBall 0 R
    
    (∀ z∈Metric.closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈Metric.closedBall (0:ℂ) 1, JFour.IsInteriorPoint (d z)) →
    NativeSelfTransverse d (Metric.closedBall (0:ℂ) 1) →
    selfTriples d (Metric.closedBall (0:ℂ) 1)=∅ →
    ∀ ε : ℝ, 0<ε → (∀ z : ℂ, |‖z‖-1|<ε → ∀ y∈K, d z≠g y) →
    ∀ (ι : Type) [Fintype ι] (B : ι → Set ℂ) (O : ι → Set X),
    (∀ j, IsCompact (B j)) → (∀ j, IsOpen (O j)) → (∀ j, MapsTo d (B j) (O j)) →
    ∃ (a : ℝ), 0<a ∧ a<ε ∧ a<1 ∧
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈Metric.closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈Metric.closedBall (0:ℂ) 1, JFour.IsInteriorPoint (β z)) ∧
      NativeSelfTransverse β (Metric.closedBall (0:ℂ) 1) ∧
      selfTriples β (Metric.closedBall (0:ℂ) 1)=∅ ∧
      RelativeReplacement d β (Metric.ball (0:ℂ) (1-a/2)) ∧
      (∀ z : ℂ, |‖z‖-1|<a/2 → β z=d z) ∧
      (∀ z : ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y∈K, β z≠g y) ∧
      PlaneMixedSurjectiveOn β g (Metric.closedBall (0:ℂ) 1 ×ˢ K) ∧
      (∀ x∈Metric.closedBall (0:ℂ) 1, ∀ y∈K, ∀ h : g y=β x,
        IsCompl (mfderiv IPlane JFour β x).range
          (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) ∧
      {p : ℂ × ℂ | p.1∈Metric.closedBall (0:ℂ) 1 ∧ p.2∈K ∧ β p.1=g p.2}.Finite ∧
      {z : ℂ | z∈Metric.closedBall (0:ℂ) 1 ∧ β z∈g '' K}.Finite ∧
      (∀ j, MapsTo β (B j) (O j)) ∧
      ActualFixedSheetTransverseStep.NativeMixedSurjectiveOn β
        (g ∘ (fun p : DifferentialGeometry.Topology.CellBoundary 3 => R • CompressionSphere.sxy p))
        (Metric.closedBall (0:ℂ) 1 ×ˢ univ) ∧
      (∀ x∈Metric.closedBall (0:ℂ) 1, ∀ x'∈Metric.closedBall (0:ℂ) 1, ∀ y∈K,
        x≠x' → β x=β x' → β x=g y → False)

end Poincare4D.ActualOriginalFixedSphereMixedTriples
#print axioms Poincare4D.ActualOriginalFixedSphereMixedTriples.fixedSphereCollaredMixedTripleTarget
