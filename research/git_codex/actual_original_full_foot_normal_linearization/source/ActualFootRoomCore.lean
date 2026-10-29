import ActualFootLinearizationTarget
import UniformNativeRoomCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (E : FullFootNormalData F e N center r coordRadius right)

omit [T2Space X] in
lemma native_foot_caller_open (hN : IsOpen N) : IsOpen (nativeFootCaller E) :=
  (e.symm.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_target hN).preimage
    (outputNormalization right).symm.continuous

omit [T2Space X] in
lemma native_axis_in_foot_caller : nativeAxis center '' closedBall center r⊆nativeFootCaller E := by
  rintro x ⟨z,hz,rfl⟩
  have hb := E.room.foot_inside hz
  have hp : (z,(0:ℂ))∈E.room.base ×ˢ ball (0:ℂ) E.room.normalRadius :=
    ⟨hb,mem_ball_self E.room.normalRadius_pos⟩
  have heq : (outputNormalization right).symm (nativeAxis center z)=e (F.H (z,0)) :=
    (congrArg (outputNormalization right).symm (foot_normalized_zero E.room z hb)).symm.trans
      ((outputNormalization right).symm_apply_apply _)
  change (outputNormalization right).symm (nativeAxis center z)∈e.target ∧
    e.symm ((outputNormalization right).symm (nativeAxis center z))∈N
  rw [heq]
  refine ⟨e.map_source (E.room.image_chart hp),?_⟩
  exact (e.left_inv (E.room.image_chart hp)).symm ▸ E.room.image_neighborhood hp

omit [T2Space X] in
lemma actual_foot_uniform (hN : IsOpen N) :
    Nonempty (UniformNativeLinearization (actualAnnularCoordinate right e F.H) center
      E.room.base E.room.normalRadius (closedBall center r) (nativeFootCaller E)) := by
  apply uniformNativeLinearizationTarget_holds _ center E.room.base E.room.normalRadius
    (closedBall center r) (nativeFootCaller E) E.room.base_open E.room.normalRadius_pos
    (foot_coordinate_smooth E.room) (foot_normalized_zero E.room)
  · intro z hz
    exact ⟨E.derivative ⟨z,hz⟩,E.derivative_eq ⟨z,hz⟩⟩
  · exact isCompact_closedBall center r
  · exact E.room.foot_inside
  · exact native_foot_caller_open E hN
  · exact native_axis_in_foot_caller E

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.actual_foot_uniform
