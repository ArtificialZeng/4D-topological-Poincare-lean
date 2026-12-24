import Submission.P4D.Port436
import Submission.P4D.LocalHandleContract
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OriginalHandleDeformation

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual coordinates and actual k1 deformation, including the complete
original free face and both attaching faces. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function EdwardsKirbyRelativeHandle
open scoped ContinuousMap

private theorem one_free_bound (x : HandleSource) (i : Fin 3) : |x.2.val i| ≤ 4 := by
  exact (norm_le_pi_norm x.2.val i).trans
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using x.2.property)

def oneSourceCoordinates : HandleSource ≃ₜ Source 1 where
  toFun x := ⟨![(x.1 : ℝ),x.2.val 0,x.2.val 1,x.2.val 2],by
    intro i
    fin_cases i
    · exact abs_le.mpr x.1.property
    · exact one_free_bound x 0
    · exact one_free_bound x 1
    · exact one_free_bound x 2⟩
  invFun x := (⟨x.val 0,abs_le.mp (x.property 0)⟩,⟨![x.val 1,x.val 2,x.val 3],by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr
    intro i
    fin_cases i
    · exact x.property 1
    · exact x.property 2
    · exact x.property 3⟩)
  left_inv x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      fin_cases i <;> rfl
  right_inv x := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : HandleSource => (x.1 : ℝ))
      exact continuous_subtype_val.comp continuous_fst
    · change Continuous (fun x : HandleSource => x.2.val 0)
      exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
    · change Continuous (fun x : HandleSource => x.2.val 1)
      exact (continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)
    · change Continuous (fun x : HandleSource => x.2.val 2)
      exact (continuous_apply 2).comp (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk
    · exact ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      fin_cases i
      · change Continuous (fun x : Source 1 => x.val 1)
        exact (continuous_apply 1).comp continuous_subtype_val
      · change Continuous (fun x : Source 1 => x.val 2)
        exact (continuous_apply 2).comp continuous_subtype_val
      · change Continuous (fun x : Source 1 => x.val 3)
        exact (continuous_apply 3).comp continuous_subtype_val

def oneTargetCoordinates : HandleSpace ≃ₜ Target 1 where
  toFun x := ⟨![(x.1 : ℝ),x.2 0,x.2 1,x.2 2],by
    intro i hi
    fin_cases i
    · exact abs_le.mpr x.1.property
    all_goals norm_num [side] at hi⟩
  invFun x := (⟨x.val 0,abs_le.mp (x.property 0 (by decide))⟩,![x.val 1,x.val 2,x.val 3])
  left_inv x := by apply Prod.ext; rfl; funext i; fin_cases i <;> rfl
  right_inv x := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · exact ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
    · apply continuous_pi
      intro i
      fin_cases i
      · change Continuous (fun x : Target 1 => x.val 1)
        exact (continuous_apply 1).comp continuous_subtype_val
      · change Continuous (fun x : Target 1 => x.val 2)
        exact (continuous_apply 2).comp continuous_subtype_val
      · change Continuous (fun x : Target 1 => x.val 3)
        exact (continuous_apply 3).comp continuous_subtype_val

private theorem attaching_one (v : E4) : attaching 1 v ↔ |v 0| = 1 := by
  constructor
  · rintro ⟨i,hi,hv⟩
    fin_cases i
    · exact hv
    all_goals norm_num [side] at hi
  · intro hv
    exact ⟨0,by decide,hv⟩

private theorem one_source_attaching (x : HandleSource) :
    |(x.1 : ℝ)| = 1 ↔ attaching 1 (oneSourceCoordinates x).val := by
  rw [attaching_one]
  rfl
private theorem one_target_attaching (x : HandleSpace) :
    |(x.1 : ℝ)| = 1 ↔ attaching 1 (oneTargetCoordinates x).val := by
  rw [attaching_one]
  rfl
private theorem one_inclusion_coordinates (x : HandleSource) :
    oneTargetCoordinates (EdwardsKirbyRelativeHandle.inclusion x) = inclusion 1 (oneSourceCoordinates x) := rfl

def oneEmbeddingCoordinates : Emb1 ≃ₜ Emb 1 :=
  embeddingCoordinates 1 oneSourceCoordinates oneTargetCoordinates
    EdwardsKirbyRelativeHandle.inclusion (fun x => |(x.1 : ℝ)| = 1) (fun x => |(x.1 : ℝ)| = 1)
    one_source_attaching one_target_attaching one_inclusion_coordinates

private theorem one_embedding_apply (e : Emb1) (x : Source 1) :
    (oneEmbeddingCoordinates e).val x = oneTargetCoordinates (e.val (oneSourceCoordinates.symm x)) := rfl

theorem oneEmbeddingCoordinates_inclusion : oneEmbeddingCoordinates EdwardsKirbyRelativeHandle.inclusionEmbedding = inclusionEmbedding 1 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change oneTargetCoordinates (EdwardsKirbyRelativeHandle.inclusion (oneSourceCoordinates.symm x)) = _
  rw [one_inclusion_coordinates,oneSourceCoordinates.apply_symm_apply]
  rfl

private theorem one_source_boundary (x : Source 1) (hx : x ∈ sourceBoundary 1) :
    oneSourceCoordinates.symm x ∈ EdwardsKirbyRelativeHandle.sourceBoundary := by
  rcases hx with ⟨i,hi⟩
  fin_cases i
  · exact Or.inl hi
  all_goals
    apply Or.inr
    have hle : ‖(oneSourceCoordinates.symm x).2.val‖ ≤ 4 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using (oneSourceCoordinates.symm x).2.property
    apply le_antisymm hle
  · have hn := norm_le_pi_norm (oneSourceCoordinates.symm x).2.val 0
    change |x.val 1| ≤ _ at hn
    change |x.val 1| = 4 at hi
    rwa [hi] at hn
  · have hn := norm_le_pi_norm (oneSourceCoordinates.symm x).2.val 1
    change |x.val 2| ≤ _ at hn
    change |x.val 2| = 4 at hi
    rwa [hi] at hn
  · have hn := norm_le_pi_norm (oneSourceCoordinates.symm x).2.val 2
    change |x.val 3| ≤ _ at hn
    change |x.val 3| = 4 at hi
    rwa [hi] at hn

/-- Actual k1 production, with no wanted deformation in its input. -/
theorem exists_one_localDeformation : Nonempty (LocalDeformation 1) := by
  obtain ⟨P,hi,Ψ,hz,hc,hb,hr,_⟩ := exists_original_handle_deformation ⊤ (by trivial)
  apply localDeformation_of_native 1 oneEmbeddingCoordinates EdwardsKirbyRelativeHandle.inclusionEmbedding
    oneEmbeddingCoordinates_inclusion P hi Ψ hz
  · intro e x hx
    rw [one_embedding_apply]
    have hn : ‖(oneSourceCoordinates.symm x).2.val‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro i
      fin_cases i
      · exact hx 1 (by decide)
      · exact hx 2 (by decide)
      · exact hx 3 (by decide)
    rw [hc e _ hn,one_inclusion_coordinates,oneSourceCoordinates.apply_symm_apply]
  · intro e t x hx
    rw [one_embedding_apply,one_embedding_apply]
    exact congrArg oneTargetCoordinates (hb e t (one_source_boundary x hx))
  · exact hr

end EdwardsKirbyUniformHandle
