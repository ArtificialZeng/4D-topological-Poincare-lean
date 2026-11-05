import NativeCoherentFamilyLocalTarget
import NativeTubeRoleNormalDictionary
import NativeTubeRoleTransversality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeCoherentFamilySigns
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
open ActualNativeTubeRoleSymmetry ActualSphereFiniteLocalDegree TransverseSphereIntersections
open ActualNativeTubeRoleCoefficient ActualNativeTubeWholeOrientation ActualNativeTubeUniformLocalThom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual per-tube choices are made ONCE for the whole index families; no
pairwise role unit is chosen or assumed to admit a row/column factorization. -/
theorem nativeCoherentFamilyLocalTarget_holds : nativeCoherentFamilyLocalTarget := by
  classical
  intro X _ _ _ _ oX I J r s hr hs O Q T S eT eS
  choose δT hδT hTδ using (fun i : I =>
    nativeTubeOutwardOrientationTarget_holds X oX (r i) (hr i) (O i) (T i))
  choose δS hδS hSδ using (fun j : J =>
    nativeTubeOutwardOrientationTarget_holds X oX (s j) (hs j) (Q j) (S j))
  choose μT hμT hTμ using (fun i : I =>
    actual_native_local_homology_uniform_unit (O i) (T i) (hr i) (eT i))
  choose μS hμS hSμ using (fun j : J =>
    actual_native_local_homology_uniform_unit (Q j) (S j) (hs j) (eS j))
  let rowUnit : I → ℤ := fun i => μT i*δT i
  let columnUnit : J → ℤ := fun j => μS j*δS j
  have hrU : ∀ i,rowUnit i=1 ∨ rowUnit i= -1 := by
    intro i
    rcases hμT i with hm|hm <;> rcases hδT i with hd|hd <;>
      norm_num [rowUnit,hm,hd]
  have hcU : ∀ j,columnUnit j=1 ∨ columnUnit j= -1 := by
    intro j
    rcases hμS j with hm|hm <;> rcases hδS j with hd|hd <;>
      norm_num [columnUnit,hm,hd]
  refine ⟨rowUnit,columnUnit,hrU,hcU,?_⟩
  intro i j a b hf hg htr p q hphysical
  let u := cellSphereDiffeomorph.symm p.val
  let v := cellSphereDiffeomorph.symm q.val
  have hm : normalSlice (O i) (T i) a u=normalSlice (Q j) (S j) b v := by
    rw [←sliceMap_source (O i) (T i) a u,←sliceMap_source (Q j) (S j) b v]
    change sliceMap (O i) (T i) a (cellSphereDiffeomorph (cellSphereDiffeomorph.symm p.val)) =
      sliceMap (Q j) (S j) b (cellSphereDiffeomorph (cellSphereDiffeomorph.symm q.val))
    simpa only [cellSphereDiffeomorph.apply_symm_apply] using hphysical
  have ht := htr u v hm
  have hreverse := actual_native_transverse_swap
    (normalSlice (O i) (T i) a) (normalSlice (Q j) (S j) b) u v hm ht
  have hleft := hSμ j (r i) (O i) (T i) a b u v hf hm ht
  have hright := hTμ i (s j) (Q j) (S j) b a v u hg hm.symm hreverse
  have hpEq : (⟨sourceSphere u,⟨sourceSphere v,(sourceMeeting u v hm).symm⟩⟩ :
      nativeHits (O i) (T i) (Q j) (S j) a b)=p := by
    apply Subtype.ext
    exact cellSphereDiffeomorph.apply_symm_apply p.val
  have hqEq : (⟨sourceSphere v,⟨sourceSphere u,(sourceMeeting v u hm.symm).symm⟩⟩ :
      nativeHits (Q j) (S j) (O i) (T i) b a)=q := by
    apply Subtype.ext
    exact cellSphereDiffeomorph.apply_symm_apply q.val
  rw [hpEq] at hleft
  rw [hqEq] at hright
  have hratio := actual_native_normal_role_ratio (O i) (T i) (Q j) (S j) a b oX u v hm
  rw [hSδ j b v,hTδ i a u] at hratio
  calc
    _ = μS j*nativeNormalDetIndex (O i) (T i) (Q j) (S j) a b u v := hleft
    _ = μS j*((δS j*δT i)*nativeNormalDetIndex (Q j) (S j) (O i) (T i) b a v u) := by
      rw [hratio]
    _ = (rowUnit i*columnUnit j)*
        (μT i*nativeNormalDetIndex (Q j) (S j) (O i) (T i) b a v u) := by
      dsimp only [rowUnit,columnUnit]
      rcases hμT i with h|h <;> rw [h] <;> ring
    _ = _ := congrArg (fun z : ℤ => (rowUnit i*columnUnit j)*z) hright.symm

#print axioms nativeCoherentFamilyLocalTarget_holds
end Poincare4D.ActualNativeCoherentFamilySigns
