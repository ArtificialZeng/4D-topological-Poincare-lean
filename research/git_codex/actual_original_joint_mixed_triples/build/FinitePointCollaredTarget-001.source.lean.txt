import OriginalOpposingCapMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointMixedTriples
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

/-- Actual avoidance of a finite set of opposing-image points, with true cap
collar and one arbitrary compact-open constraint retained on the SAME map. -/
def finitePointCollaredAvoidanceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g d : ℂ → X), ContMDiff IPlane JFour ∞ d →
    ∀ (K : Set ℂ) (D : Set X), D.Finite → D⊆g '' K →
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈closedBall (0:ℂ) 1, JFour.IsInteriorPoint (d z)) →
    NativeSelfTransverse d (closedBall (0:ℂ) 1) →
    selfTriples d (closedBall (0:ℂ) 1)=∅ →
    ∀ ε : ℝ, 0<ε →
    (∀ z:ℂ, |‖z‖-1|<ε → ∀ y∈K, d z≠g y) →
    ∀ (B : Set ℂ) (O : Set X), IsCompact B → IsOpen O → MapsTo d B O →
    ∃ a : ℝ, 0<a ∧ a<ε ∧ a<1 ∧
      ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
        (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour β z)) ∧
        (∀ z∈closedBall (0:ℂ) 1, JFour.IsInteriorPoint (β z)) ∧
        NativeSelfTransverse β (closedBall (0:ℂ) 1) ∧
        selfTriples β (closedBall (0:ℂ) 1)=∅ ∧
        RelativeReplacement d β (ball (0:ℂ) (1-a)) ∧
        (∀ z:ℂ, |‖z‖-1|<a → β z=d z) ∧
        Disjoint (β '' closedBall (0:ℂ) 1) D ∧ MapsTo β B O

end Poincare4D.ActualOriginalJointMixedTriples
#print axioms Poincare4D.ActualOriginalJointMixedTriples.finitePointCollaredAvoidanceTarget
