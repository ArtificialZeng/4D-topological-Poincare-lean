import ResidualCellSourceBoundaryCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualBoundary
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalJointPlumbing
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {f g : ℂ → X} {S C : Set ℂ} {x y : ℂ} {q : X}

/-- Actual pointwise original-source marking on the ENTIRE left source circle. -/
theorem native_left_sphere_coordinates (P : IsolatedMixedPlumbing f g S C x y q)
    (z : ℂ) (hz : z∈sphere x P.plumbing.radius) :
    P.plumbing.normalForm.chart (f z)=(z-x,0) :=
  P.left_entire_axis z (actual_left_foot P (sphere_subset_closedBall hz))
    (left_source_mapsTo P (sphere_subset_closedBall hz))

theorem native_right_sphere_coordinates (P : IsolatedMixedPlumbing f g S C x y q)
    (z : ℂ) (hz : z∈sphere y P.plumbing.radius) :
    P.plumbing.normalForm.chart (g z)=(0,z-y) :=
  P.right_entire_axis z (actual_right_foot P (sphere_subset_closedBall hz))
    (right_source_mapsTo P (sphere_subset_closedBall hz))

/-- Surjectivity uses ORIGINAL source x+u in the SAME chart, not an arbitrary
circle parameterization or an unmarked homeomorphism. -/
theorem native_left_sphere_image (P : IsolatedMixedPlumbing f g S C x y q) :
    P.plumbing.normalForm.chart '' (f '' sphere x P.plumbing.radius)=leftBoundary P.plumbing.radius := by
  apply Set.Subset.antisymm
  · rintro w ⟨v,⟨z,hz,rfl⟩,rfl⟩
    rw [native_left_sphere_coordinates P z hz]
    refine ⟨?_,rfl⟩
    simpa only [mem_sphere,dist_zero_right,dist_eq_norm,sub_zero] using hz
  · intro w hw
    let z := x+w.1
    have heq : z-x=w.1 := by dsimp [z]; abel
    have hz : z∈sphere x P.plumbing.radius := by
      simpa only [mem_sphere,dist_zero_right,dist_eq_norm,sub_zero,heq] using hw.1
    refine ⟨f z,⟨z,hz,rfl⟩,?_⟩
    rw [native_left_sphere_coordinates P z hz,heq]
    exact Prod.ext rfl hw.2.symm

theorem native_right_sphere_image (P : IsolatedMixedPlumbing f g S C x y q) :
    P.plumbing.normalForm.chart '' (g '' sphere y P.plumbing.radius)=rightBoundary P.plumbing.radius := by
  apply Set.Subset.antisymm
  · rintro w ⟨v,⟨z,hz,rfl⟩,rfl⟩
    rw [native_right_sphere_coordinates P z hz]
    refine ⟨?_,rfl⟩
    simpa only [mem_sphere,dist_zero_right,dist_eq_norm,sub_zero] using hz
  · intro w hw
    let z := y+w.2
    have heq : z-y=w.2 := by dsimp [z]; abel
    have hz : z∈sphere y P.plumbing.radius := by
      simpa only [mem_sphere,dist_zero_right,dist_eq_norm,sub_zero,heq] using hw.1
    refine ⟨g z,⟨z,hz,rfl⟩,?_⟩
    rw [native_right_sphere_coordinates P z hz,heq]
    exact Prod.ext hw.2.symm rfl

end Poincare4D.ActualOriginalResidualBoundary
#print axioms Poincare4D.ActualOriginalResidualBoundary.native_left_sphere_image
#print axioms Poincare4D.ActualOriginalResidualBoundary.native_right_sphere_image
