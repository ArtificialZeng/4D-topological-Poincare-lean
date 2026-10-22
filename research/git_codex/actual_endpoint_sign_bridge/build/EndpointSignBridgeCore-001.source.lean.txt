import EndpointSignBridgeTarget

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


/-- The actual tube is injective; no point-identification certificate is assumed. -/
theorem actual_slice_point_injective
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (a : NormalBall r) : Injective (normalSlice O T a) := by
  intro u v h
  have hT : T (a,u) = T (a,v) := Subtype.ext h
  exact congrArg Prod.snd (T.injective hT)

/-- The SAME family endpoints supply the sphere-point equalities needed by
regular-arc independence, before the cooriented indices are compared. -/
theorem actualEndpointSignBridgeTarget_holds : actualEndpointSignBridgeTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W f g mate sign P D hG p hleft _hright
    η₀ η₁ t₀ t₁ hη₀ hη₁ hr₀ hr₁ hp₀ hp₁
  have hL₀ : normalSlice O T a (γL 0) = p.val.val := by
    rw [E.edges.F.left_arc 0,hleft]
    exact ((P p).smooth.left_agrees (0:unitInterval)).symm.trans (hG p).1.1
  have hL₁ : normalSlice O T a (γL 1) = (mate p.val).val := by
    rw [E.edges.F.left_arc 1,hleft]
    exact ((P p).smooth.left_agrees (1:unitInterval)).symm.trans (hG p).1.2.1
  have hs₀ : γL 0 = η₀ t₀ := actual_slice_point_injective O T a (hL₀.trans hp₀.symm)
  have hs₁ : γL 1 = η₁ t₁ := actual_slice_point_injective O T a (hL₁.trans hp₁.symm)
  have hi₀ := original_endpoint_index_independent E 0 (Or.inl rfl) η₀ t₀ hη₀ hs₀ hr₀
  have hi₁ := original_endpoint_index_independent E 1 (Or.inr rfl) η₁ t₁ hη₁ hs₁ hr₁
  refine ⟨hs₀,hs₁,hi₀,hi₁,?_⟩
  rw [hi₀,hi₁]
  have hn := actual_endpoint_determinants_ne_zero E
  exact (compatibility_iff_original_endpoint_product W).trans
    (integer_sign_cancel_iff hn.1 hn.2).symm

#print axioms actualEndpointSignBridgeTarget_holds
end Poincare4D.ActualEndpointSignBridge
