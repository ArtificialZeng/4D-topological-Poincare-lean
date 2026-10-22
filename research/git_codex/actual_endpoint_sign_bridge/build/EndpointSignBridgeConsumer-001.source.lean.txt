import EndpointSignBridgeCore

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


/-- Fully expanded unchanged frozen raw type. -/
theorem exact_raw_endpoint_sign_bridge :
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
 := actualEndpointSignBridgeTarget_holds

/-- Genuine opposite local native indices, with no desired endpoint sign premise. -/
theorem compatible_of_actual_opposite_native_indices :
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
    actualCoorientedArcIndex O T Q S a η₀ t₀ +
      actualCoorientedArcIndex O T Q S a η₁ t₁ = 0 → EndpointCompatibility E := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W f g mate sign P D hG p hleft hright η₀ η₁ t₀ t₁ hη₀ hη₁ hr₀ hr₁ hp₀ hp₁ hopposite
  exact (actualEndpointSignBridgeTarget_holds X r s O T Q S a b A γL γR E W f g mate sign P D hG p hleft hright η₀ η₁ t₀ t₁ hη₀ hη₁ hr₀ hr₁ hp₀ hp₁).2.2.2.2.mpr hopposite

/-- Labels may be used ONLY after their equality to the two actual native
readings is supplied. The upstream sign-reversal output is separate from G. -/
theorem compatible_of_geometrically_identified_labels :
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
    (∀ x, sign (mate x) = -sign x) →
    actualCoorientedArcIndex O T Q S a η₀ t₀ = sign p.val →
    actualCoorientedArcIndex O T Q S a η₁ t₁ = sign (mate p.val) →
    EndpointCompatibility E := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W f g mate sign P D hG p hleft hright η₀ η₁ t₀ t₁ hη₀ hη₁ hr₀ hr₁ hp₀ hp₁ hreverse hsign₀ hsign₁
  apply compatible_of_actual_opposite_native_indices X r s O T Q S a b A γL γR E W f g mate sign P D hG p hleft hright η₀ η₁ t₀ t₁ hη₀ hη₁ hr₀ hr₁ hp₀ hp₁
  rw [hsign₀,hsign₁,hreverse p.val]
  simp

#print axioms compatible_of_actual_opposite_native_indices
#print axioms compatible_of_geometrically_identified_labels
end Poincare4D.ActualEndpointSignBridge
