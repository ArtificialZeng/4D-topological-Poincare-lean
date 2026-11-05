import NativeTubeUniformLocalHomology
import NativeTubeRoleNormalDictionary
import NativeTubeRoleTransversality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeUniformLocalThom
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
open ActualNativeTubeRoleSymmetry ActualSphereFiniteLocalDegree TransverseSphereIntersections
open ActualNativeTubeRoleCoefficient ActualNativeTubeWholeOrientation
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- ONE unit before ALL normal parameters and all actual finite transverse
meetings. Both full source-fibre points refer to the SAME physical point. -/
theorem nativeTubeRoleThomTarget_holds : nativeTubeRoleThomTarget := by
  intro X _ _ _ _ oX r s hr hs O T Q S eT eS
  obtain ⟨δS,hδS,hS⟩ := nativeTubeOutwardOrientationTarget_holds X oX s hs Q S
  obtain ⟨δT,hδT,hT⟩ := nativeTubeOutwardOrientationTarget_holds X oX r hr O T
  obtain ⟨μS,hμS,hLS⟩ := actual_native_local_homology_uniform_unit Q S hs eS
  obtain ⟨μT,hμT,hLT⟩ := actual_native_local_homology_uniform_unit O T hr eT
  let U : ℤ := μS*μT*δS*δT
  have hU : U=1 ∨ U= -1 := by
    rcases hμS with hμS|hμS <;> rcases hμT with hμT|hμT <;>
      rcases hδS with hδS|hδS <;> rcases hδT with hδT|hδT <;>
      norm_num [U,hμS,hμT,hδS,hδT]
  refine ⟨U,hU,?_⟩
  intro a b hf hg htr p q hphysical
  let u := cellSphereDiffeomorph.symm p.val
  let v := cellSphereDiffeomorph.symm q.val
  have hm : normalSlice O T a u=normalSlice Q S b v := by
    rw [←sliceMap_source O T a u,←sliceMap_source Q S b v]
    change sliceMap O T a (cellSphereDiffeomorph (cellSphereDiffeomorph.symm p.val)) =
      sliceMap Q S b (cellSphereDiffeomorph (cellSphereDiffeomorph.symm q.val))
    simpa only [cellSphereDiffeomorph.apply_symm_apply] using hphysical
  have ht := htr u v hm
  have hreverse := actual_native_transverse_swap
    (normalSlice O T a) (normalSlice Q S b) u v hm ht
  have hleft := hLS r O T a b u v hf hm ht
  have hright := hLT s Q S b a v u hg hm.symm hreverse
  have hpEq : (⟨sourceSphere u,⟨sourceSphere v,(sourceMeeting u v hm).symm⟩⟩ :
      nativeHits O T Q S a b)=p := by
    apply Subtype.ext
    exact cellSphereDiffeomorph.apply_symm_apply p.val
  have hqEq : (⟨sourceSphere v,⟨sourceSphere u,(sourceMeeting v u hm.symm).symm⟩⟩ :
      nativeHits Q S O T b a)=q := by
    apply Subtype.ext
    exact cellSphereDiffeomorph.apply_symm_apply q.val
  rw [hpEq] at hleft
  rw [hqEq] at hright
  have hratio := actual_native_normal_role_ratio O T Q S a b oX u v hm
  rw [hS b v,hT a u] at hratio
  calc
    _ = μS*nativeNormalDetIndex O T Q S a b u v := hleft
    _ = μS*((δS*δT)*nativeNormalDetIndex Q S O T b a v u) := by rw [hratio]
    _ = U*(μT*nativeNormalDetIndex Q S O T b a v u) := by
      rcases hμT with h|h <;> rw [h] <;> dsimp only [U] <;> rw [h] <;> ring
    _ = _ := congrArg (fun k : ℤ => U*k) hright.symm

#print axioms nativeTubeRoleThomTarget_holds
end Poincare4D.ActualNativeTubeUniformLocalThom
