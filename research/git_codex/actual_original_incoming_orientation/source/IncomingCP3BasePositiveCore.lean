import CP3PositiveCompatibilityTools
import IncomingJunctionParentCore
import IncomingParentSeamCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)

theorem incomingCP3BasePositiveCompatibilityTarget_holds : incomingCP3BasePositiveCompatibilityTarget := by
  intro T v
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b
    obtain ⟨Q,hQ,hQl,hIP,_⟩ := incomingParentSeamSignsTarget_holds T v
    have hO := Incoming.parentCoord_image_open T v
    apply positive_compatibility_of_actual_inverse_coordinates _ _
      (parentCoord (T.sign 0 (T.children 0 v).1) (T.children 0 v).2) Q
    intro p q h
    have hp := Incoming.par_seam T v rfl p q h
    refine ⟨(contDiff_parentCoord _ _).contDiffAt,?_,hQl q ⟨q.2,hp.1⟩,hp.2,?_,?_⟩
    · rw [hp.2]
      exact hQ.contDiffAt (hO.mem_nhds ⟨q,⟨q.2,hp.1⟩,rfl⟩)
    · obtain ⟨_,hre,_,hu,_,hρ⟩ := seamSrc_facts (Incoming.seamDelta_lt T v) q.2
      exact parent_coordinate_det_positive _ _ ⟨hre.1.le,hre.2.le⟩ (hu.trans (Incoming.seamDelta_lt T v)) hρ
    · rw [hp.2]
      exact hIP q ⟨q.2,hp.1⟩
  · intro b
    apply positive_child_window_compatibility _ _ (T.kinkCount 1 v)
      (FiniteCorrectedOuterMark.correction (T.sign 1 v)) (Incoming.seamDelta T v) (3*Real.pi/2)
      (Incoming.seamDelta_pos T v)
    · intro q
      exact Incoming.win_seam_child (seamSrc_facts (Incoming.seamDelta_lt T v) q.2).2.1
    · intro q
      exact Incoming.childR_lt T v q.2
    · intro p q h
      exact (Incoming.child_seam T v p q h).2
  · intro b D
    apply positive_child_window_compatibility _ _ (T.kinkCount 1 v)
      (FiniteCorrectedOuterMark.correction (T.sign 1 v)) (Incoming.seamDelta T v) (Real.pi/2)
      (Incoming.seamDelta_pos T v)
    · intro q
      exact Incoming.win_cross_child (Incoming.cross_facts D q.2).1
    · intro q
      have hf := Incoming.cross_facts D q.2
      have hr := ThreeStageSmoothAtlas.outerRadius_gt (T.kinkCount 1 v)
      linarith [(abs_lt.mp hf.2.2.1).2]
    · intro p q h
      exact (Incoming.childcp3_cross D p q h).2
  · intro b j
    apply positive_child_window_compatibility _ _ (T.kinkCount 1 v)
      (FiniteCorrectedOuterMark.correction (T.sign 1 v)) (Incoming.seamDelta T v) (2*Real.pi*jTau j)
      (Incoming.seamDelta_pos T v)
    · intro q
      exact Incoming.jWin T v j q.2
    · intro q
      exact Incoming.jR_lt T v j q.2
    · intro p q h
      exact (Incoming.child_j T v j p q h).2
  · intro b j
    obtain ⟨Q,hQ,hQl,hIP⟩ := incomingJunctionParentInverseOrientationTarget_holds T v j
    obtain ⟨_,hO,_,_⟩ := Incoming.jParent_inverse T v j
    apply positive_parent_block_coordinate_compatibility (T.sign 0 (T.children 0 v).1) b
      (Incoming.jLab T v j) _ _ (Incoming.jParent T v j) Q
    · intro p q h
      exact Incoming.par_j T v j p q h
    · intro q him
      exact Incoming.cda_jParent T v j q.2 him
    · intro q him
      exact hQ.contDiffAt (hO.mem_nhds ⟨q,⟨q.2,him⟩,rfl⟩)
    · intro q him
      exact hQl q ⟨q.2,him⟩
    · intro q him
      exact incomingJunctionParentOrientationTarget_holds T v j q ⟨q.2,him⟩
    · intro q him
      exact hIP q ⟨q.2,him⟩

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingCP3BasePositiveCompatibilityTarget_holds
