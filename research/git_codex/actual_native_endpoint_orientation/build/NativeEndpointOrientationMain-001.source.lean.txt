import ActualAuxiliaryOrientationConstancy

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

/-- Full unchanged raw endpoint target. Only the original ambient orientation,
tubes and matched edges are inputs; chart-frame continuity and auxiliary constancy
are actual producers, not hypotheses. -/
theorem nativeEndpointOrientationConstancyTarget_holds :
    nativeEndpointOrientationConstancyTarget := by
  intro X _ _ _ _ oX r s O T Q S a b A γL γR E
  have h0 : (0:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have haux := (auxiliary_orientation_sign_locallyConstant oX E).apply_eq_of_preconnectedSpace
    (⟨0,h0⟩ : Icc (0:ℝ) 1) (⟨1,h1⟩ : Icc (0:ℝ) 1)
  have hchi : correctedEndpointFactor oX E 0=correctedEndpointFactor oX E 1 :=
    (corrected_endpoint_eq_auxiliary_sign oX E 0 (Or.inl rfl) h0).trans
      (haux.trans (corrected_endpoint_eq_auxiliary_sign oX E 1 (Or.inr rfl) h1).symm)
  refine ⟨hchi,corrected_endpoint_factor_sign oX E 0 (Or.inl rfl),?_⟩
  intro t hend
  rcases hend with rfl|rfl
  · exact corrected_endpoint_coefficient_conversion oX E 0 (Or.inl rfl)
  · rw [hchi]
    exact corrected_endpoint_coefficient_conversion oX E 1 (Or.inr rfl)

end Poincare4D.ActualNativeEndpointOrientation
#print axioms Poincare4D.ActualNativeEndpointOrientation.nativeEndpointOrientationConstancyTarget_holds
