import NativeTubeRoleReadZeroTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleReadZero
open DifferentialGeometry.Topology DifferentialGeometry.Homology
open ActualSmoothMorseNormalProducts ManifoldRelativeImmersion NormalTubeParallelTransversality
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalNormalTubeCollapse
open ActualOriginalHomologicalIncidence ActualSphereHomologyOutwardComparison
open ActualNativeTubeRoleCoefficient ActualNativeTubeIntegralDegree
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual composition of global role symmetry and the canonical ordinary /
reduced integral-degree dictionary. The role unit is proved nonzero internally;
no desired zero, positive sign, generator or injectivity certificate is input. -/
theorem nativeTubeRoleReadZeroTarget_holds : nativeTubeRoleReadZeroTarget := by
  intro X _ _ _ _ oX r s hr hs O T Q S eS
  let eT := normalDiskOnePointSphere r hr
  obtain ⟨u,hu,hrole⟩ :=
    actual_native_tube_role_coefficient X oX r s hr hs O T Q S eT eS
  have hu0 : u ≠ 0 := by
    rcases hu with h|h <;> rw [h] <;> norm_num
  refine ⟨eT,rfl,u,hu,hrole,?_⟩
  intro Y _ eY a b
  have hread := (actual_native_tube_integral_degree X r O T eT (sliceMap Q S b)).2 Y eY
  apply hread.trans
  constructor
  · intro hz
    rw [hrole a b,hz,mul_zero]
  · intro hz
    have hp : u * tubeIncidenceDegree O T eT (sliceMap Q S b) = 0 :=
      (hrole a b).symm.trans hz
    exact (mul_eq_zero.mp hp).resolve_left hu0

#print axioms nativeTubeRoleReadZeroTarget_holds
end Poincare4D.ActualNativeTubeRoleReadZero
