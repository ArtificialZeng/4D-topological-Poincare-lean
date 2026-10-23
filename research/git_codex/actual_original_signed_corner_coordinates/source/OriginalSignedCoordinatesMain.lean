import OriginalEndpointCoordinateFactor
import OriginalEndpointSignAlgebra
import OriginalEndpointClockMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalSignedCornerCoordinates
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open WhitneyBoundaryRealization CleanArcRealization ActualNativeRoundPositionProducer
open ActualSphereCoorientationIndex ActualEndpointIntersectionCoefficients
open ActualEndpointWhitneyDeterminants ActualCoorientedBoundaryPair
open ActualOriginalCornerCompatibilityNext ActualOriginalCornerEndpointClocks
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The native opposite intersection coefficients yield the two actual corner
volumes with the same sign in the fixed original ambient and source charts.
No orientation normalization, open-clock equality or volume-sign premise is added. -/
theorem originalSignedCornerCoordinateTarget_holds : originalSignedCornerCoordinateTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B Φ c cM cleared
    hsource hzero hc hcM hgerm hopposite
  let δ := Φ.symm ∘ globalHalfDiskMap B.beta
  let χ := Φ.symm ∘ originalSphereMap Q S b ∘ cM.symm
  let stationary := Φ.symm ∘ cleared ∘ c.symm
  have hx := original_right_arc_chart_target E W F N B Φ hsource hzero
  have h₀ := original_endpoint_coordinate_factor E Φ c cM cleared hc hcM hgerm
    0 (Or.inl rfl) (by simp) (hx 0 (by simp))
  have h₁ := original_endpoint_coordinate_factor E Φ c cM cleared hc hcM hgerm
    1 (Or.inr rfl) (by simp) (hx 1 (by simp))
  norm_num only at h₀ h₁
  simp only [Complex.ofReal_neg,Complex.ofReal_one] at h₀ h₁
  have hsourceFactors := original_fixed_source_factor_products E c cM hc hcM
  have hframe := original_ambient_factor_product_pos E W F N B Φ hsource hzero
  have hdelta : endpointDelta E 0 * endpointDelta E 1 < 0 := by
    have hindices : integerSign (endpointDelta E 0)+integerSign (endpointDelta E 1)=0 := by
      simpa only [actualCoorientedArcIndex,original_arcReadingDet_eq_endpointDelta E 0,
        original_arcReadingDet_eq_endpointDelta E 1] using hopposite
    exact (integer_sign_cancel_iff (actual_endpoint_determinants_ne_zero E).1
      (actual_endpoint_determinants_ne_zero E).2).mp hindices
  have hintersection := negative_product_of_actual_factors h₀ h₁
    hsourceFactors.1 hsourceFactors.2 hframe hdelta
  change intersectionDet (fderiv ℝ stationary (-1:ℂ)) (fderiv ℝ χ (-1:ℂ)) *
    intersectionDet (fderiv ℝ stationary (1:ℂ)) (fderiv ℝ χ (1:ℂ)) < 0 at hintersection
  rw [intersectionDet_symm (fderiv ℝ stationary (-1:ℂ)),
    intersectionDet_symm (fderiv ℝ stationary (1:ℂ))] at hintersection
  obtain ⟨hreal₀,hreal₁,himag₀,himag₁⟩ := originalEndpointClockTarget_holds X r s O T Q S a b A
    γL γR E W F N B Φ c cM cleared hsource hzero hc hcM hgerm
  have hv₀ : cornerEndpointVolume δ χ stationary (-1) =
      intersectionDet (fderiv ℝ χ (-1:ℂ)) (fderiv ℝ stationary (-1:ℂ)) := by
    have h := corner_volume_eq (fderiv ℝ δ (-1:ℂ)) (fderiv ℝ χ (-1:ℂ))
      (fderiv ℝ stationary (-1:ℂ)) 1 hreal₀ (by simpa only [one_smul] using himag₀)
    simpa only [cornerEndpointVolume,boundaryColumns,Complex.ofReal_neg,
      Complex.ofReal_one,one_mul] using h
  have hv₁ : cornerEndpointVolume δ χ stationary 1 =
      -intersectionDet (fderiv ℝ χ (1:ℂ)) (fderiv ℝ stationary (1:ℂ)) := by
    have h := corner_volume_eq (fderiv ℝ δ (1:ℂ)) (fderiv ℝ χ (1:ℂ))
      (fderiv ℝ stationary (1:ℂ)) (-1) hreal₁ (by simpa only [neg_one_smul] using himag₁)
    simpa only [cornerEndpointVolume,boundaryColumns,Complex.ofReal_one,neg_one_mul] using h
  change 0 < cornerEndpointVolume δ χ stationary (-1) * cornerEndpointVolume δ χ stationary 1
  rw [hv₀,hv₁,mul_neg]
  exact neg_pos.mpr hintersection

#print axioms originalSignedCornerCoordinateTarget_holds
end Poincare4D.ActualOriginalSignedCornerCoordinates
