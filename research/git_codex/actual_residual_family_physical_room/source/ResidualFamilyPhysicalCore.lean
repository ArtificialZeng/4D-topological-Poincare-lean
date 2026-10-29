import ResidualFamilyNativeCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualResidualFamilyPhysicalRoom
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalFootProduct
open ActualUniformZeroFamilyRoom

/-- The ACTUAL compact residual, including the empty/holey case, supplies every
generic compact-time room input from the old tube. No embedding is an input. -/
theorem residualFamilyPhysicalRoomTarget_holds : residualFamilyPhysicalRoomTarget := by
  intro X _ _ _ _ d S R U F T hR Psi rho hRho hSmooth hZero hInv
  have hSmoothOld : ContDiffOn ℝ ∞ Psi (univ ×ˢ (T.base ×ˢ ball (0:ℂ) rho)) :=
    hSmooth.mono (fun q hq => ⟨hq.1,mem_univ _,hq.2.2⟩)
  have hCaller : IsOpen (T.base ×ˢ ball (0:ℂ) T.radius) := T.base_open.prod isOpen_ball
  have hZeroCaller : (fun z : ℂ => (z,(0:ℂ))) '' R ⊆ T.base ×ˢ ball (0:ℂ) T.radius := by
    rintro p ⟨z,hz,rfl⟩
    exact ⟨T.source_contains hz,mem_ball_self T.radius_pos⟩
  obtain ⟨C⟩ := uniformZeroFamilyRoomTarget_holds Psi T.base rho R
    (T.base ×ˢ ball (0:ℂ) T.radius) T.base_open hRho hSmoothOld
    (fun t z _ => hZero t z) (fun t z _ => hInv t z) hR T.source_contains hCaller hZeroCaller
  exact ⟨{
    coordinate := C
    coordinate_native_smooth := residual_coordinate_native T C
    coordinate_local_diffeomorph := residual_coordinate_local T C
    physical_open_embedding := residual_physical_embedding T C
    physical_native_smooth := residual_physical_native T C
    physical_local_diffeomorph := residual_physical_local T C
    physical_full_rank := residual_physical_rank T C
    physical_image := fun t ht p hp => T.image_in (C.image_in t ht hp)
    physical_zero := fun t ht z hz => by
      rw [C.zero t ht z hz]
      exact T.zero z (C.base_old hz)
    physical_chain := residual_physical_chain T C
    zero_chain := residual_physical_zero_chain T C
  }⟩

end Poincare4D.ActualResidualFamilyPhysicalRoom
#print axioms Poincare4D.ActualResidualFamilyPhysicalRoom.residualFamilyPhysicalRoomTarget_holds
