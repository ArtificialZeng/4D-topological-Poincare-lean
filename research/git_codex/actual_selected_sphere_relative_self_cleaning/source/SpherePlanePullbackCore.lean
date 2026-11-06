import SpherePlanePullbackLiteral

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualSelectedSphereRelativeSelfCleaning
open Set Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)

theorem actual_sphere_plane_pullback : spherePlanePullbackTarget := by
  intro X _ _ _ _ S hS hRank hInterior pole e hSource hTarget hSmoothInv hInvRank
  refine ⟨hS.comp hSmoothInv, ?_, fun z => hInterior (e.symm z), ?_, ?_⟩
  · intro z
    change Injective (mfderiv IPlane JFour (S ∘ e.symm) z)
    rw [mfderiv_comp z ((hS (e.symm z)).mdifferentiableAt (by simp))
      ((hSmoothInv z).mdifferentiableAt (by simp))]
    exact (hRank (e.symm z)).comp (hInvRank z)
  · intro z
    have hz : z ∈ e.target := by
      rw [hTarget]
      exact mem_univ z
    have hzSource : e.symm z ∈ e.source := e.toPartialEquiv.map_target hz
    have hzPole : e.symm z ≠ pole := by simpa [hSource] using hzSource
    exact ⟨hz, hzSource, hzPole, e.toPartialEquiv.right_inv hz, rfl⟩
  · intro p hp
    have hpSource : p ∈ e.source := by simpa [hSource] using hp
    have hLeft := e.toPartialEquiv.left_inv hpSource
    exact ⟨hpSource, e.toPartialEquiv.map_source hpSource, hLeft, congrArg S hLeft⟩

theorem actual_sphere_plane_pullback_literal : spherePlanePullbackLiteralTarget :=
  spherePlanePullback_exact.mp actual_sphere_plane_pullback

end Poincare4D.ActualSelectedSphereRelativeSelfCleaning

#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.actual_sphere_plane_pullback
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.actual_sphere_plane_pullback_literal
