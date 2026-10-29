import CP3PositiveCompatibilityTools
import OldJunctionParentCore
import OldParentSeamInverseCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)

theorem oldCP3BasePositiveCompatibilityTarget_holds : oldCP3BasePositiveCompatibilityTarget := by
  intro T v
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b
    obtain ⟨Q,hQ,hQl,hIP⟩ := oldParentSeamInverseOrientationTarget_holds T v
    have hO := ThreeStageSmoothAtlas.parentCoord_image_open T v
    apply positive_compatibility_of_actual_inverse_coordinates _ _
      (parentCoord (T.sign 1 (T.children 1 v).1) (T.children 1 v).2) Q
    intro p q h
    have hp := ThreeStageSmoothAtlas.par_seam T v rfl p q h
    refine ⟨(contDiff_parentCoord _ _).contDiffAt,?_,hQl q ⟨q.2,hp.1⟩,hp.2,?_,?_⟩
    · rw [hp.2]
      exact hQ.contDiffAt (hO.mem_nhds ⟨q,⟨q.2,hp.1⟩,rfl⟩)
    · obtain ⟨_,hre,_,hu,_,hρ⟩ := seamSrc_facts (ThreeStageSmoothAtlas.seamDelta_lt T v) q.2
      exact parent_coordinate_det_positive _ _ ⟨hre.1.le,hre.2.le⟩ (hu.trans (ThreeStageSmoothAtlas.seamDelta_lt T v)) hρ
    · rw [hp.2]
      exact hIP q ⟨q.2,hp.1⟩
  · intro b
    apply positive_child_window_compatibility _ _ (T.kinkCount 2 v)
      (FiniteCorrectedOuterMark.correction (T.sign 2 v)) (ThreeStageSmoothAtlas.seamDelta T v) (3*Real.pi/2)
      (ThreeStageSmoothAtlas.seamDelta_pos T v)
    · intro q
      exact Incoming.win_seam_child (seamSrc_facts (ThreeStageSmoothAtlas.seamDelta_lt T v) q.2).2.1
    · intro q
      exact ThreeStageSmoothAtlas.childR_lt T v q.2
    · intro p q h
      exact (ThreeStageSmoothAtlas.child_seam T v p q h).2
  · intro b D
    apply positive_child_window_compatibility _ _ (T.kinkCount 2 v)
      (FiniteCorrectedOuterMark.correction (T.sign 2 v)) (ThreeStageSmoothAtlas.seamDelta T v) (Real.pi/2)
      (ThreeStageSmoothAtlas.seamDelta_pos T v)
    · intro q
      exact Incoming.win_cross_child (ThreeStageSmoothAtlas.cross_facts D q.2).1
    · intro q
      have hf := ThreeStageSmoothAtlas.cross_facts D q.2
      have hr := ThreeStageSmoothAtlas.outerRadius_gt (T.kinkCount 2 v)
      linarith [(abs_lt.mp hf.2.2.1).2]
    · intro p q h
      exact (ThreeStageSmoothAtlas.childcp3_cross D p q h).2
  · intro b j
    apply positive_child_window_compatibility _ _ (T.kinkCount 2 v)
      (FiniteCorrectedOuterMark.correction (T.sign 2 v)) (ThreeStageSmoothAtlas.seamDelta T v) (2*Real.pi*jTau j)
      (ThreeStageSmoothAtlas.seamDelta_pos T v)
    · intro q
      exact ThreeStageSmoothAtlas.jWin T v j q.2
    · intro q
      exact ThreeStageSmoothAtlas.jR_lt T v j q.2
    · intro p q h
      exact (ThreeStageSmoothAtlas.child_j T v j p q h).2
  · intro b j
    obtain ⟨Q,hQ,hQl,hIP⟩ := oldJunctionParentInverseOrientationTarget_holds T v j
    obtain ⟨_,hO,_,_⟩ := ThreeStageSmoothAtlas.jParent_inverse T v j
    apply positive_parent_block_coordinate_compatibility (T.sign 1 (T.children 1 v).1) b
      (ThreeStageSmoothAtlas.jLab T v j) _ _ (ThreeStageSmoothAtlas.jParent T v j) Q
    · intro p q h
      exact ThreeStageSmoothAtlas.par_j T v j p q h
    · intro q him
      exact ThreeStageSmoothAtlas.cda_jParent T v j q.2 him
    · intro q him
      exact hQ.contDiffAt (hO.mem_nhds ⟨q,⟨q.2,him⟩,rfl⟩)
    · intro q him
      exact hQl q ⟨q.2,him⟩
    · intro q him
      exact oldJunctionParentOrientationTarget_holds T v j q ⟨q.2,him⟩
    · intro q him
      exact hIP q ⟨q.2,him⟩

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldCP3BasePositiveCompatibilityTarget_holds
