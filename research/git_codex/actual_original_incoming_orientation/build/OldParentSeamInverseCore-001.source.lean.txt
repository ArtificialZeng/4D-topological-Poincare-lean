import OldPositiveCompatibilityTarget
import IncomingSeamInverseCalculusCore
import IncomingParentDeterminantCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Topology
open scoped ContDiff
open ThreeStageSmoothAtlas

theorem oldParentSeamInverseOrientationTarget_holds : oldParentSeamInverseOrientationTarget := by
  intro T v
  obtain ⟨Q,hQ,hQl⟩ := parentQ T v
  let F := parentCoord (T.sign 1 (T.children 1 v).1) (T.children 1 v).2
  let U := seamSrc (seamDelta T v) seamEps ∩ {q : ℂ × ℂ | q.1.im<0}
  have hUo : IsOpen U := (isOpen_seamSrc _ _).inter isOpen_imneg
  have hO : IsOpen (F '' U) := parentCoord_image_open T v
  refine ⟨Q,hQ,hQl,?_⟩
  intro q hq
  apply inverse_det_positive_of_actual_germ F Q q
  · exact (contDiff_parentCoord _ _).differentiable (by simp) q
  · exact (hQ.contDiffAt (hO.mem_nhds ⟨q,hq,rfl⟩)).differentiableAt (by simp)
  · filter_upwards [hUo.mem_nhds hq] with y hy
    exact hQl y hy
  · obtain ⟨_,hre,_,hu,_,hρ⟩ := seamSrc_facts (seamDelta_lt T v) hq.1
    exact parent_coordinate_det_positive _ _ ⟨hre.1.le,hre.2.le⟩ (hu.trans (seamDelta_lt T v)) hρ

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldParentSeamInverseOrientationTarget_holds
