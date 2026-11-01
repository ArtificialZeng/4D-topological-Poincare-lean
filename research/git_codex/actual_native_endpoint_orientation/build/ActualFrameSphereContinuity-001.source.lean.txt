import ActualSecondTubeFrame

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeEndpointOrientation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualEndpointWhitneyDeterminants
open ActualEndpointIntersectionCoefficients ActualSphereCoorientationIndex
open ActualOrientedPlumbingSigns ActualIntersectionSign ManifoldRelativeImmersion
open CleanSphereArcs ActualWhitneyCircle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualNativeOrientationNextSpec

open CanonicalSphereArcNormal
open ActualMorseSphereNormalFraming (openInclusionDerivative)


variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Genuine native TOTAL-space continuity of the canonical cross column.
This asserts no continuity of its untransported native coordinate values. -/
theorem right_cross_column_total_continuous
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    Continuous (fun t : ℝ => (⟨normalSlice Q S b (γR t),
      mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) JFour (normalSlice Q S b) (γR t)
        (canonicalNativeNormal γR t)⟩ : TangentBundle JFour X)) := by
  have h := ((normalSlice_smooth Q S b).continuous_tangentMap (by simp)).comp
    (canonicalNativeNormal_continuous γR (local_ribbon_curve_smooth E.edges.F.V))
  exact h

/-- Genuine native TOTAL-space continuity of the actual original right velocity column. -/
theorem right_velocity_column_total_continuous
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    Continuous (fun t : ℝ => (⟨normalSlice Q S b (γR t),
      mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) JFour (normalSlice Q S b) (γR t)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γR t 1)⟩ : TangentBundle JFour X)) := by
  have hi : Continuous (fun t : ℝ => (⟨t,(1:ℝ)⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hv := ((local_ribbon_curve_smooth E.edges.F.V).continuous_tangentMap (by simp)).comp hi
  exact ((normalSlice_smooth Q S b).continuous_tangentMap (by simp)).comp hv

end Poincare4D.ActualNativeEndpointOrientation
#print axioms Poincare4D.ActualNativeEndpointOrientation.right_velocity_column_total_continuous
