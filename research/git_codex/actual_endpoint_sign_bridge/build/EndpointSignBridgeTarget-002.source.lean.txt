import CoorientedBoundaryFinal
import SmoothSignedBoundaryTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.ActualEndpointSignBridge
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionNormalFrame NormalTubeParallelTransversality
open ActualWholeWhitneyBoundarySection ActualEndpointWhitneyDeterminants
open ActualEndpointIntersectionCoefficients ActualSphereCoorientationIndex
open ActualCoorientedBoundaryPair
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual local index presentations at the two ORIGINAL family intersections.
The reference curves need not be the chosen matched arcs. Their native sphere
derivatives and canonical radial-cross normals determine the displayed signs.
No compatibility, comparison of signs, successful frame or cancellation is an
input. The final iff exposes exactly the genuine local cancellation required.
The abstract `sign` field only indexes the existing family; it is never asserted
to equal a native geometric index without a separate visible hypothesis. -/
def actualEndpointSignBridgeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E)
    (f g : C(CleanSphereArcs.SphereTwo,X))
    (mate : ActualIntersection f g ≃ ActualIntersection f g)
    (sign : ActualIntersection f g → ℤ)
    (P : PositiveIndex sign → LiftedSmoothPair JFour f g)
    (D : PositiveIndex sign → C(ClosedDisk,X)),
    SignedFamilyGeometry f g mate sign (fun p => (P p).smooth.pair) D →
    ∀ p : PositiveIndex sign,
    A.arcs.leftExtension = (P p).smooth.leftExtension →
    A.arcs.rightExtension = (P p).smooth.rightExtension →
    ∀ (η₀ η₁ : ℝ → CellBoundary 3) (t₀ t₁ : ℝ),
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ η₀ →
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ η₁ →
    Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η₀ t₀) →
    Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η₁ t₁) →
    normalSlice O T a (η₀ t₀) = p.val.val →
    normalSlice O T a (η₁ t₁) = (mate p.val).val →
    γL 0 = η₀ t₀ ∧ γL 1 = η₁ t₁ ∧
      actualCoorientedArcIndex O T Q S a η₀ t₀ = integerSign (endpointDelta E 0) ∧
      actualCoorientedArcIndex O T Q S a η₁ t₁ = integerSign (endpointDelta E 1) ∧
      (EndpointCompatibility E ↔
        actualCoorientedArcIndex O T Q S a η₀ t₀ +
          actualCoorientedArcIndex O T Q S a η₁ t₁ = 0)

end Poincare4D.ActualEndpointSignBridge
