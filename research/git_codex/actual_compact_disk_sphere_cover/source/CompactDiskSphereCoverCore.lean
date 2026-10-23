import CompactDiskSphereCoverTarget

noncomputable section
set_option autoImplicit false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualCompactDiskSphereCover
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)

/-- Every point of the closed unit disk is the actual first two coordinates
of a point on the existing standard sphere, including the equator. -/
theorem sphere_projection_covers_closedBall :
    closedBall (0 : ℂ) 1 ⊆ range CompressionSphere.sxy := by
  intro z hz
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hh : Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hxy : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  let v : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, Real.sqrt (1 - ‖z‖ ^ 2)]
  have hv : ‖v‖ = 1 := by
    have h2 : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [v, Real.norm_eq_abs, sq_abs]
      simp
      nlinarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  refine ⟨⟨v,hv⟩,?_⟩
  apply Complex.ext <;> simp [CompressionSphere.sxy,CompressionSphere.sx,
    CompressionSphere.sy,v]

/-- The scale is obtained from compact boundedness, not a coverage assumption. -/
theorem compactDiskSphereCoverTarget_holds : compactDiskSphereCoverTarget := by
  intro K hK
  obtain ⟨R,hR,hbound⟩ := hK.isBounded.exists_pos_norm_le
  let q : CellBoundary 3 → ℂ := fun p => R • CompressionSphere.sxy p
  refine ⟨R,q,hR,rfl,?_,?_⟩
  · exact (contMDiff_const : ContMDiff SphereModel 𝓘(ℝ,ℝ) ∞ (fun _ : CellBoundary 3 => R)).smul
      ActualIncomingJointCollar.compression_sxy_smooth
  · intro z hz
    have hzR : ‖R⁻¹ • z‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),inv_mul_eq_div]
      exact (div_le_one hR).mpr (hbound z hz)
    obtain ⟨p,hp⟩ := sphere_projection_covers_closedBall (mem_closedBall_zero_iff.mpr hzR)
    refine ⟨p,?_⟩
    change R • CompressionSphere.sxy p = z
    rw [hp,smul_smul,mul_inv_cancel₀ (ne_of_gt hR),one_smul]

end Poincare4D.ActualCompactDiskSphereCover
#print axioms Poincare4D.ActualCompactDiskSphereCover.compactDiskSphereCoverTarget_holds
