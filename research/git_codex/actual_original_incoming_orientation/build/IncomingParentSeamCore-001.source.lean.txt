import IncomingSeamInverseCalculusCore
import IncomingParentDeterminantCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Metric Topology
open scoped ContDiff
open ThreeStageSmoothAtlas

/-- Produce the actual IFT parent inverse with sign control only on its true
image, then discharge both signs at every original root/seam intersection. -/
theorem incomingParentSeamSignsTarget_holds : incomingParentSeamSignsTarget := by
  intro T v
  obtain ⟨Q,hQ,hQl⟩ := Incoming.parentQ T v
  let F := parentCoord (T.sign 0 (T.children 0 v).1) (T.children 0 v).2
  let S := seamSrc (Incoming.seamDelta T v) seamEps
  let U := S ∩ {q : ℂ × ℂ | q.1.im < 0}
  have hUo : IsOpen U :=
    (isOpen_seamSrc _ _).inter (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const)
  have hImageOpen : IsOpen (F '' U) := Incoming.parentCoord_image_open T v
  have hP : ∀ q ∈ S,0 < LinearMap.det (fderiv ℝ F q).toLinearMap := by
    intro q hq
    have hδ := Incoming.seamDelta_lt T v
    obtain ⟨_,hre,_,hu,_,hρ⟩ := seamSrc_facts hδ hq
    exact parent_coordinate_det_positive _ _ ⟨hre.1.le,hre.2.le⟩ (hu.trans hδ) hρ
  have hIP : ∀ q ∈ U,0 < LinearMap.det (fderiv ℝ Q (F q)).toLinearMap := by
    intro q hq
    have hQ' : DifferentiableAt ℝ Q (F q) :=
      (hQ.contDiffAt (hImageOpen.mem_nhds ⟨q,hq,rfl⟩)).differentiableAt (by simp)
    have hF : DifferentiableAt ℝ F q := (contDiff_parentCoord _ _).differentiable (by simp) q
    have hEq : (Q ∘ F) =ᶠ[𝓝 q] id := by
      filter_upwards [hUo.mem_nhds hq] with y hy
      exact hQl y hy
    exact inverse_det_positive_of_actual_germ F Q q hF hQ' hEq (hP q hq.1)
  refine ⟨Q,hQ,hQl,hIP,?_⟩
  intro b p q h
  have hp := Incoming.par_seam T v rfl p q h
  constructor
  · rw [hp.2]
    exact hIP q.val ⟨q.property,hp.1⟩
  · exact hP q.val q.property

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingParentSeamSignsTarget_holds
