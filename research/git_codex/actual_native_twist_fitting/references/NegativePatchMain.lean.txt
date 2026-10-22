import NegativeLocalCore
import NegativePatchLinear
import NegativePatchNeighborhood
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualNegativeLocalWinding
open ActualIntegerFramingObstruction ActualFramingCoordinateNaturality
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch

theorem negativePatchCircleTarget_holds : negativePatchCircleTarget := by
  intro τ h0 h1 ht hp
  refine ⟨orientation_at_zero ht,?_,?_⟩
  · intro q ha
    rw [ClosedBoundaryTwistPatch.quotientEquiv_mk]
    exact ClosedBoundaryTwistPatch.reading_e1 q
  · obtain ⟨R,hR,hdom,hcont⟩ := patch_neighborhood h0 h1 ht
    have hdet : LinearMap.det (complexDerivativeEquiv τ hp : ℂ→ₗ[ℝ]ℂ)<0 := by
      rw [complexDerivative_det]
      have := mul_pos Real.pi_pos hp
      nlinarith
    obtain ⟨ε,he,heR,hcircle⟩ := negativeLocalCircleTarget_holds patchSection (center τ) R
      (complexDerivativeEquiv τ hp) hR hcont (patch_center_zero ht) (patch_hasFDerivAt ht hp) hdet
    refine ⟨ε,he,?_⟩
    intro r hr hre
    have hin : ∀ z : Circle, center τ+(r:ℂ)*(z:ℂ)∈ball (center τ) R := by
      intro z
      rw [mem_ball,dist_eq_norm]
      simpa [abs_of_pos hr] using hre.trans heR
    constructor
    · intro z
      have hq := hdom _ (hin z)
      change Complex.equivRealProdCLM (center τ+(r:ℂ)*(z:ℂ))∈interior rectangle ∧
        aCoeff (Complex.equivRealProdCLM (center τ+(r:ℂ)*(z:ℂ)))≠0 at hq
      rw [parameter_coordinates] at hq
      exact hq
    · obtain ⟨c,hval,_hhom,hw⟩ := hcircle r hr hre
      refine ⟨c,?_,hw⟩
      intro z
      have hz := hval z
      change (c z).val=complexify (sectionReading (Complex.equivRealProdCLM (center τ+(r:ℂ)*(z:ℂ)))) at hz
      rw [parameter_coordinates] at hz
      exact hz
end Poincare4D.ActualNegativeLocalWinding
