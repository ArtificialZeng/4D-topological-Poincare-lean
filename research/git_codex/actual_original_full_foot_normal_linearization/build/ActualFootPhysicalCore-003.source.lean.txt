import ActualFootRoomCore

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
  (K : UniformNativeLinearization (actualAnnularCoordinate right e F.H) center
    E.room.base E.room.normalRadius (closedBall center r) (nativeFootCaller E))

omit [T2Space X] in
lemma physical_foot_smooth : ContMDiffOn 𝓘(ℝ,ℝ × (ℂ × ℂ)) JFour ∞ (physicalFootInterpolation E)
    (K.time ×ˢ (K.base ×ˢ ball (0:ℂ) K.radius)) := by
  have hc := (outputNormalization right).symm.contDiff.comp_contDiffOn K.joint_smooth
  exact e.symm.contMDiffOn.comp hc.contMDiffOn (fun q hq => (K.image_in q.1 hq.1 hq.2).1)

omit [T2Space X] in
lemma physical_foot_in (t : ℝ) (ht : t∈K.time) : MapsTo (fun p => physicalFootInterpolation E (t,p))
    (K.base ×ˢ ball (0:ℂ) K.radius) N := fun _ hp => (K.image_in t ht hp).2

omit [T2Space X] in
lemma physical_foot_zero (t : ℝ) (ht : t∈K.time) {z : ℂ} (hz : z∈K.base) :
    physicalFootInterpolation E (t,(z,0))=d z := by
  have hb := K.base_old hz
  have hp : (z,(0:ℂ))∈E.room.base ×ˢ ball (0:ℂ) E.room.normalRadius :=
    ⟨hb,mem_ball_self E.room.normalRadius_pos⟩
  unfold physicalFootInterpolation
  rw [K.zero t ht z hz]
  rw [show nativeAxis center z=actualAnnularCoordinate right e F.H (z,0) from
    (foot_normalized_zero E.room z hb).symm]
  change e.symm ((outputNormalization right).symm ((outputNormalization right) (e (F.H (z,0)))))=d z
  rw [(outputNormalization right).symm_apply_apply]
  exact (e.left_inv (E.room.image_chart hp)).trans (E.room.footTube.zero z (E.room.base_tube hb))

omit [T2Space X] in
lemma physical_foot_one {p : ℂ × ℂ} (hp : p∈K.base ×ˢ ball (0:ℂ) K.radius) :
    physicalFootInterpolation E (1,p)=F.H p := by
  have hold : p∈E.room.base ×ˢ ball (0:ℂ) E.room.normalRadius :=
    ⟨K.base_old hp.1,ball_subset_ball K.radius_lt.le hp.2⟩
  simp only [physicalFootInterpolation,nativeInterpolation,sub_self,zero_smul,one_smul,zero_add]
  change e.symm ((outputNormalization right).symm ((outputNormalization right) (e (F.H p))))=F.H p
  rw [(outputNormalization right).symm_apply_apply]
  exact e.left_inv (E.room.image_chart hold)

omit [T2Space X] in
lemma physical_foot_embedding (t : ℝ) (ht : t∈K.time) : IsOpenEmbedding
    (fun p : K.base ×ˢ ball (0:ℂ) K.radius => physicalFootInterpolation E (t,p.val)) := by
  let f : (K.base ×ˢ ball (0:ℂ) K.radius) → e.target := fun p =>
    ⟨(outputNormalization right).symm (nativeInterpolation (actualAnnularCoordinate right e F.H) center (t,p.val)),
      (K.image_in t ht p.property).1⟩
  have hraw : IsOpenEmbedding (fun p : K.base ×ˢ ball (0:ℂ) K.radius =>
      (outputNormalization right).symm (nativeInterpolation (actualAnnularCoordinate right e F.H) center (t,p.val))) :=
    (outputNormalization right).symm.toHomeomorph.isOpenEmbedding.comp (K.open_embedding t ht)
  have hcod : IsOpenEmbedding f := IsOpenEmbedding.of_comp f e.open_target.isOpenEmbedding_subtypeVal hraw
  exact e.symm.toOpenPartialHomeomorph.isOpenEmbedding_restrict.comp hcod

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.physical_foot_embedding
