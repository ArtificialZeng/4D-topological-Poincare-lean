import NativeTubeFixedNormalTarget
import NativeTubeRoleFiniteReduction
import NativeTubeRoleNormalDictionary
import NativeTubeRoleLocalHomology
import NativeTubeRoleTransversality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
open ActualNativeTubeRoleSymmetry ActualSphereFiniteLocalDegree TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The exact full global role target reduces to the SMALLER genuine fixed
normal orientation producer. All finite positions, generator factors, hit
transport, both projection transversality and all-normal extension are proved
internally. This conditional reduction is not itself a global supplier. -/
theorem nativeTubeRoleCoefficient_of_fixedNormalOrientation
    (hfixed : nativeTubeFixedNormalOrientationTarget) : nativeTubeRoleCoefficientTarget := by
  intro X _ _ _ _ oX r s hr hs O T Q S eT eS
  obtain ⟨a₀,b₀,hf,hg,htr⟩ := exists_actual_finite_transverse_pair O T Q S hr hs
  obtain ⟨E,hpoint,_hback,_hfinite,hsum⟩ :=
    actual_native_hit_exchange X r s O T Q S a₀ b₀
  obtain ⟨δS,hδS,hS⟩ := hfixed X oX s hs Q S b₀
  obtain ⟨δT,hδT,hT⟩ := hfixed X oX r hr O T a₀
  obtain ⟨μS,hμS,hLS⟩ := actual_native_local_homology_unit O T Q S a₀ b₀ eS
  obtain ⟨μT,hμT,hLT⟩ := actual_native_local_homology_unit Q S O T b₀ a₀ eT
  let U : ℤ := μS * μT * δS * δT
  have hU : U = 1 ∨ U = -1 := by
    rcases hμS with hμS|hμS <;> rcases hμT with hμT|hμT <;>
      rcases hδS with hδS|hδS <;> rcases hδT with hδT|hδT <;>
      norm_num [U,hμS,hμT,hδS,hδT]
  have hlocal (p : nativeHits O T Q S a₀ b₀) :
      actualTubeSourceIndex Q S eS (sliceMap O T a₀) b₀ hf p =
        U * actualTubeSourceIndex O T eT (sliceMap Q S b₀) a₀ hg (E p) := by
    let u := cellSphereDiffeomorph.symm p.val
    let v := cellSphereDiffeomorph.symm (E p).val
    have hm : normalSlice O T a₀ u = normalSlice Q S b₀ v := (hpoint p).symm
    have ht := htr u v hm
    have hreverse := actual_native_transverse_swap (normalSlice O T a₀) (normalSlice Q S b₀) u v hm ht
    have hleft := hLS u v hf hm ht
    have hright := hLT v u hg hm.symm hreverse
    have hpEq : (⟨sourceSphere u,⟨sourceSphere v,(sourceMeeting u v hm).symm⟩⟩ :
        nativeHits O T Q S a₀ b₀) = p := by
      apply Subtype.ext
      exact cellSphereDiffeomorph.apply_symm_apply p.val
    have hqEq : (⟨sourceSphere v,⟨sourceSphere u,(sourceMeeting v u hm.symm).symm⟩⟩ :
        nativeHits Q S O T b₀ a₀) = E p := by
      apply Subtype.ext
      exact cellSphereDiffeomorph.apply_symm_apply (E p).val
    rw [hpEq] at hleft
    rw [hqEq] at hright
    have hratio := actual_native_normal_role_ratio O T Q S a₀ b₀ oX u v hm
    rw [hS v,hT u] at hratio
    calc
      _ = μS * nativeNormalDetIndex O T Q S a₀ b₀ u v := hleft
      _ = μS * ((δS * δT) * nativeNormalDetIndex Q S O T b₀ a₀ v u) := by rw [hratio]
      _ = U * (μT * nativeNormalDetIndex Q S O T b₀ a₀ v u) := by
        rcases hμT with h|h <;> rw [h] <;> dsimp only [U] <;> rw [h] <;> ring
      _ = _ := congrArg (fun k : ℤ => U*k) hright.symm
  have hcount : tubeIncidenceDegree Q S eS (sliceMap O T a₀) =
      U * tubeIncidenceDegree O T eT (sliceMap Q S b₀) := by
    let _ := hf.fintype
    let _ := hg.fintype
    calc
      _ = ∑ᶠ p : nativeHits O T Q S a₀ b₀,
          actualTubeSourceIndex Q S eS (sliceMap O T a₀) b₀ hf p :=
        (originalTubeFiniteLocalDegreeTarget_holds X s Q S eS (sliceMap O T a₀) b₀ hf).2
      _ = ∑ᶠ q : nativeHits Q S O T b₀ a₀,
          actualTubeSourceIndex Q S eS (sliceMap O T a₀) b₀ hf (E.symm q) := hsum _
      _ = ∑ᶠ q : nativeHits Q S O T b₀ a₀,
          U * actualTubeSourceIndex O T eT (sliceMap Q S b₀) a₀ hg q := by
        apply finsum_congr
        intro q
        simpa only [E.apply_symm_apply] using hlocal (E.symm q)
      _ = U * ∑ᶠ q : nativeHits Q S O T b₀ a₀,
          actualTubeSourceIndex O T eT (sliceMap Q S b₀) a₀ hg q := by
        simp only [finsum_eq_sum_of_fintype,Finset.mul_sum]
      _ = _ := congrArg (fun k : ℤ => U*k)
        (originalTubeFiniteLocalDegreeTarget_holds X r O T eT (sliceMap Q S b₀) a₀ hg).2.symm
  refine ⟨U,hU,?_⟩
  intro a b
  have ha := tube_incidence_parallel Q S eS O T a a₀
  have hb := tube_incidence_parallel O T eT Q S b b₀
  rw [nativeTubeSphere_eq_sliceMap O T a,nativeTubeSphere_eq_sliceMap O T a₀] at ha
  rw [nativeTubeSphere_eq_sliceMap Q S b,nativeTubeSphere_eq_sliceMap Q S b₀] at hb
  exact ha.trans (hcount.trans (congrArg (fun k : ℤ => U*k) hb.symm))

#print axioms nativeTubeRoleCoefficient_of_fixedNormalOrientation
end Poincare4D.ActualNativeTubeRoleCoefficient
