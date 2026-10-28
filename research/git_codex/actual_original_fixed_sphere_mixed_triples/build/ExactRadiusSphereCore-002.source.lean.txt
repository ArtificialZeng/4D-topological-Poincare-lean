import ExactRadiusSphereTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFixedSphereMixedTriples
open Set Function Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)

/-- The fixed explicit radius is the original one; no larger auxiliary image
can introduce sphere coincidences outside the actual opposing source disk. -/
theorem exactRadiusSphereTarget_holds : exactRadiusSphereTarget := by
  intro R hR
  refine ⟨?_,?_⟩
  · exact (contMDiff_const : ContMDiff SphereModel 𝓘(ℝ,ℝ) ∞
      (fun _ : CellBoundary 3 => R)).smul ActualIncomingJointCollar.compression_sxy_smooth
  · apply Subset.antisymm
    · rintro z ⟨p,rfl⟩
      apply mem_closedBall_zero_iff.mpr
      have hxy : ‖CompressionSphere.sxy p‖≤1 := by
        have heq := CompressionSphere.norm_sxy_sq p
        nlinarith [norm_nonneg (CompressionSphere.sxy p),sq_nonneg (CompressionSphere.sh p)]
      rw [norm_smul,Real.norm_of_nonneg hR.le]
      simpa using mul_le_mul_of_nonneg_left hxy hR.le
    · intro z hz
      have hzR : ‖R⁻¹ • z‖≤1 := by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),inv_mul_eq_div]
        exact (div_le_one hR).mpr (mem_closedBall_zero_iff.mp hz)
      obtain ⟨p,hp⟩ := ActualCompactDiskSphereCover.sphere_projection_covers_closedBall
        (mem_closedBall_zero_iff.mpr hzR)
      refine ⟨p,?_⟩
      change R • CompressionSphere.sxy p = z
      rw [hp,smul_smul,mul_inv_cancel₀ (ne_of_gt hR),one_smul]

end Poincare4D.ActualOriginalFixedSphereMixedTriples
#print axioms Poincare4D.ActualOriginalFixedSphereMixedTriples.exactRadiusSphereTarget_holds
