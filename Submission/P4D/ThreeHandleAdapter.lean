import Submission.P4D.Port436
import Submission.P4D.LocalHandleContract
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OriginalIndexThreeDeformation

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual k3 coordinates and the already constructed original deformation.
This file is compiled only after the canonical promotion is accepted. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function EdwardsKirbyIndexThree
open scoped ContinuousMap

def threeSourceCoordinates : K3 ≃ₜ Source 3 where
  toFun x := ⟨![(x.1.1.1 : ℝ),(x.1.1.2 : ℝ),(x.1.2 : ℝ),x.2.val],by
    intro i
    fin_cases i
    · exact abs_le.mpr x.1.1.1.property
    · exact abs_le.mpr x.1.1.2.property
    · exact abs_le.mpr x.1.2.property
    · change |x.2.val| ≤ 4
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using x.2.property⟩
  invFun x := (((⟨x.val 0,abs_le.mp (x.property 0)⟩,⟨x.val 1,abs_le.mp (x.property 1)⟩),
      ⟨x.val 2,abs_le.mp (x.property 2)⟩),⟨x.val 3,by
        rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
        exact x.property 3⟩)
  left_inv _ := rfl
  right_inv x := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : K3 => (x.1.1.1 : ℝ))
      fun_prop
    · change Continuous (fun x : K3 => (x.1.1.2 : ℝ))
      fun_prop
    · change Continuous (fun x : K3 => (x.1.2 : ℝ))
      fun_prop
    · change Continuous (fun x : K3 => x.2.val)
      fun_prop
  continuous_invFun := by
    exact (((((continuous_apply 0).comp continuous_subtype_val).subtype_mk _).prodMk
      (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)).prodMk
      (((continuous_apply 2).comp continuous_subtype_val).subtype_mk _)).prodMk
      (((continuous_apply 3).comp continuous_subtype_val).subtype_mk _)

private theorem three_target_set : MultiCoordinateBlock.carrier MultiCoordinateBlock.indexThree = targetSet 3 := by
  ext v
  rw [MultiCoordinateBlock.indexThree_coordinates]
  constructor
  · rintro ⟨h0,h1,h2⟩ i hi
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · norm_num [side] at hi
  · intro h
    exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩

def threeTargetCoordinates : M3 ≃ₜ Target 3 :=
  indexThreeBlockHomeomorph.trans (Homeomorph.setCongr three_target_set)

private theorem attaching_three (v : E4) :
    attaching 3 v ↔ (|v 0| = 1 ∨ |v 1| = 1) ∨ |v 2| = 1 := by
  constructor
  · rintro ⟨i,hi,hv⟩
    fin_cases i
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr hv)
    · exact Or.inr hv
    · norm_num [side] at hi
  · rintro ((h | h) | h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩

private theorem three_source_attaching (x : K3) :
    attachingBoundary x.1 ↔ attaching 3 (threeSourceCoordinates x).val := by
  rw [attaching_three]
  rfl
private theorem three_target_attaching (x : M3) :
    attachingBoundary x.1 ↔ attaching 3 (threeTargetCoordinates x).val := by
  rw [attaching_three]
  rfl
private theorem three_inclusion_coordinates (x : K3) :
    threeTargetCoordinates (inclusion3 x) = inclusion 3 (threeSourceCoordinates x) := rfl

def threeEmbeddingCoordinates : Emb3 ≃ₜ Emb 3 :=
  embeddingCoordinates 3 threeSourceCoordinates threeTargetCoordinates inclusion3
    (fun x => attachingBoundary x.1) (fun x => attachingBoundary x.1)
    three_source_attaching three_target_attaching three_inclusion_coordinates
private theorem three_embedding_apply (e : Emb3) (x : Source 3) :
    (threeEmbeddingCoordinates e).val x = threeTargetCoordinates (e.val (threeSourceCoordinates.symm x)) := rfl

theorem threeEmbeddingCoordinates_inclusion :
    threeEmbeddingCoordinates inclusionEmbedding3 = inclusionEmbedding 3 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change threeTargetCoordinates (inclusion3 (threeSourceCoordinates.symm x)) = _
  rw [three_inclusion_coordinates,threeSourceCoordinates.apply_symm_apply]
  rfl

private theorem three_source_boundary (x : Source 3) (hx : x ∈ sourceBoundary 3) :
    threeSourceCoordinates.symm x ∈ sourceBoundary3 := by
  rcases hx with ⟨i,hi⟩
  fin_cases i
  · exact Or.inl (Or.inl (Or.inl hi))
  · exact Or.inl (Or.inl (Or.inr hi))
  · exact Or.inl (Or.inr hi)
  · exact Or.inr hi

/-- Concrete consumption of the accepted original index-three theorem. -/
theorem exists_three_localDeformation : Nonempty (LocalDeformation 3) := by
  obtain ⟨P,hi,Ψ,hz,hc,hb,hr,_⟩ := exists_original_indexThree_deformation ⊤ (by trivial)
  apply localDeformation_of_native 3 threeEmbeddingCoordinates inclusionEmbedding3
    threeEmbeddingCoordinates_inclusion P hi Ψ hz
  · intro e x hx
    rw [three_embedding_apply,hc e _ (hx 3 (by decide)),three_inclusion_coordinates,
      threeSourceCoordinates.apply_symm_apply]
  · intro e t x hx
    rw [three_embedding_apply,three_embedding_apply]
    exact congrArg threeTargetCoordinates (hb e t (three_source_boundary x hx))
  · exact hr

end EdwardsKirbyUniformHandle
