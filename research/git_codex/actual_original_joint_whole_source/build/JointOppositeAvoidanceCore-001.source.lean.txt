import JointWholeSourceTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointWholeSource
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalJointPlumbing

/-- Two actual cap sources over a physical self center contradict WHOLE-S
mixed-axis injectivity whenever the opposing image contains that center. -/
theorem capSelfImagesAvoidOpposingTarget_holds : capSelfImagesAvoidOpposingTarget := by
  intro X _ _ _ _ cap g S C J
  apply Set.disjoint_left.mpr
  intro q hq hg
  obtain ⟨y,hy,hgy⟩ := hg
  let qc : SelfCenters cap S := ⟨q,hq⟩
  let x := J.capSelf.leftPoint qc
  have hx : x∈S := J.capSelf.left_mem qc
  have hcap : cap x=q := J.capSelf.left_value qc
  let p : MixedPairs cap g S C := ⟨(x,y),hx,hy,hcap.trans hgy.symm⟩
  apply self_image_not_mem_mixed_neighborhood (J.mixed.localData p) q hq
  rw [←hcap]
  exact (J.mixed.localData p).center_mem

end Poincare4D.ActualOriginalJointWholeSource
#print axioms Poincare4D.ActualOriginalJointWholeSource.capSelfImagesAvoidOpposingTarget_holds
