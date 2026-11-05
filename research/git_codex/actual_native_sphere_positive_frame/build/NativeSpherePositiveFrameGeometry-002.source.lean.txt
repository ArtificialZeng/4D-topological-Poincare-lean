import NativeSpherePositiveFrameTarget
import CapSignFrames

noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff Classical RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualNativeSpherePositiveFrame
open DifferentialGeometry.Topology (CellBoundary)
open ActualSmoothMorseNormalProducts (E2 E3)
open ActualCompressionCapSign (positiveFrame inclusionD outwardDet lift_tangent)
open ActualNativeChartMixedCoefficient (cap_reference_frame)
open CanonicalSphereArcNormal (real_inner_dot)

theorem spherePositiveFrameExistsTarget_holds : spherePositiveFrameExistsTarget := by
  intro p
  by_cases hz : CompressionSphere.sh p = 0
  · have hpz : p.val 2 = 0 := hz
    let a : E3 := !₂[-p.val 1, p.val 0, 0]
    let b : E3 := !₂[0, 0, 1]
    have ha : ⟪p.val, a⟫_ℝ = 0 := by
      rw [real_inner_dot]
      simp [a, dotProduct, Fin.sum_univ_three]
      ring
    have hb : ⟪p.val, b⟫_ℝ = 0 := by
      rw [real_inner_dot]
      simp [b, dotProduct, Fin.sum_univ_three, hpz]
    obtain ⟨u, hu⟩ := lift_tangent p a ha
    obtain ⟨w, hw⟩ := lift_tangent p b hb
    refine ⟨u, w, ?_⟩
    have hs := CompressionSphere.sphere_eq p
    change p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1 at hs
    unfold positiveFrame
    rw [hu, hw]
    simp [outwardDet, a, b, Matrix.det_fin_three]
    nlinarith [hs, hpz]
  · obtain ⟨u, w, h, _, _⟩ := cap_reference_frame p hz
    exact ⟨u, w, h⟩

#print axioms spherePositiveFrameExistsTarget_holds
end Poincare4D.ActualNativeSpherePositiveFrame
