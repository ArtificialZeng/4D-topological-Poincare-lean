import Submission.P4D.Port436
import Submission.P4D.LocalHandleContract
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.IndexTwoDeformation

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The accepted actual k2 construction in the same rectangular coordinates. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function EdwardsKirbyMultiHandle
open scoped ContinuousMap

private theorem two_free_bound (x : Source2) (i : Fin 2) : |x.2.val i| ≤ 4 :=
  (norm_le_pi_norm x.2.val i).trans
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using x.2.property)

def twoSourceCoordinates : Source2 ≃ₜ Source 2 where
  toFun x := ⟨![(x.1.1 : ℝ),(x.1.2 : ℝ),x.2.val 0,x.2.val 1],by
    intro i
    fin_cases i
    · exact abs_le.mpr x.1.1.property
    · exact abs_le.mpr x.1.2.property
    · exact two_free_bound x 0
    · exact two_free_bound x 1⟩
  invFun x := ((⟨x.val 0,abs_le.mp (x.property 0)⟩,⟨x.val 1,abs_le.mp (x.property 1)⟩),
    ⟨![x.val 2,x.val 3],by
      rw [Metric.mem_closedBall,dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr
      intro i
      fin_cases i
      · exact x.property 2
      · exact x.property 3⟩)
  left_inv x := by apply Prod.ext; rfl; apply Subtype.ext; funext i; fin_cases i <;> rfl
  right_inv x := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : Source2 => (x.1.1 : ℝ))
      exact continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    · change Continuous (fun x : Source2 => (x.1.2 : ℝ))
      exact continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    · change Continuous (fun x : Source2 => x.2.val 0)
      exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
    · change Continuous (fun x : Source2 => x.2.val 1)
      exact (continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk
    · exact (((continuous_apply 0).comp continuous_subtype_val).subtype_mk _).prodMk
        (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      fin_cases i
      · change Continuous (fun x : Source 2 => x.val 2)
        exact (continuous_apply 2).comp continuous_subtype_val
      · change Continuous (fun x : Source 2 => x.val 3)
        exact (continuous_apply 3).comp continuous_subtype_val

private theorem two_target_set : indexTwoCarrier = targetSet 2 := by
  ext v
  constructor
  · rintro ⟨h0,h1⟩ i hi
    fin_cases i
    · exact h0
    · exact h1
    all_goals norm_num [side] at hi
  · intro h
    exact ⟨h 0 (by decide),h 1 (by decide)⟩

def twoTargetCoordinates : Space2 ≃ₜ Target 2 :=
  indexTwoBlockHomeomorph.trans (Homeomorph.setCongr two_target_set)

private theorem attaching_two (v : E4) : attaching 2 v ↔ |v 0| = 1 ∨ |v 1| = 1 := by
  constructor
  · rintro ⟨i,hi,hv⟩
    fin_cases i
    · exact Or.inl hv
    · exact Or.inr hv
    all_goals norm_num [side] at hi
  · rintro (h | h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩

private theorem two_source_attaching (x : Source2) :
    sideBoundary x.1 ↔ attaching 2 (twoSourceCoordinates x).val := by
  rw [attaching_two]
  rfl
private theorem two_target_attaching (x : Space2) :
    sideBoundary x.1 ↔ attaching 2 (twoTargetCoordinates x).val := by
  rw [attaching_two]
  rfl
private theorem two_inclusion_coordinates (x : Source2) :
    twoTargetCoordinates (inclusion2 x) = inclusion 2 (twoSourceCoordinates x) := rfl

def twoEmbeddingCoordinates : Emb2 ≃ₜ Emb 2 :=
  embeddingCoordinates 2 twoSourceCoordinates twoTargetCoordinates inclusion2
    (fun x => sideBoundary x.1) (fun x => sideBoundary x.1)
    two_source_attaching two_target_attaching two_inclusion_coordinates
private theorem two_embedding_apply (e : Emb2) (x : Source 2) :
    (twoEmbeddingCoordinates e).val x = twoTargetCoordinates (e.val (twoSourceCoordinates.symm x)) := rfl

theorem twoEmbeddingCoordinates_inclusion : twoEmbeddingCoordinates inclusionEmbedding2 = inclusionEmbedding 2 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change twoTargetCoordinates (inclusion2 (twoSourceCoordinates.symm x)) = _
  rw [two_inclusion_coordinates,twoSourceCoordinates.apply_symm_apply]
  rfl

private theorem two_source_boundary (x : Source 2) (hx : x ∈ sourceBoundary 2) :
    twoSourceCoordinates.symm x ∈ sourceBoundary2 := by
  rcases hx with ⟨i,hi⟩
  fin_cases i
  · exact Or.inl (Or.inl hi)
  · exact Or.inl (Or.inr hi)
  all_goals
    apply Or.inr
    have hle : ‖(twoSourceCoordinates.symm x).2.val‖ ≤ 4 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using (twoSourceCoordinates.symm x).2.property
    apply le_antisymm hle
  · have hn := norm_le_pi_norm (twoSourceCoordinates.symm x).2.val 0
    change |x.val 2| ≤ _ at hn
    change |x.val 2| = 4 at hi
    rwa [hi] at hn
  · have hn := norm_le_pi_norm (twoSourceCoordinates.symm x).2.val 1
    change |x.val 3| ≤ _ at hn
    change |x.val 3| = 4 at hi
    rwa [hi] at hn

/-- Concrete consumption of the actual original index-two deformation. -/
theorem exists_two_localDeformation : Nonempty (LocalDeformation 2) := by
  obtain ⟨P,hi,Ψ,hz,hc,hb,hr,_⟩ := exists_original_indexTwo_deformation ⊤ (by trivial)
  apply localDeformation_of_native 2 twoEmbeddingCoordinates inclusionEmbedding2
    twoEmbeddingCoordinates_inclusion P hi Ψ hz
  · intro e x hx
    rw [two_embedding_apply]
    have hn : ‖(twoSourceCoordinates.symm x).2.val‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro i
      fin_cases i
      · exact hx 2 (by decide)
      · exact hx 3 (by decide)
    rw [hc e _ hn,two_inclusion_coordinates,twoSourceCoordinates.apply_symm_apply]
  · intro e t x hx
    rw [two_embedding_apply,two_embedding_apply]
    exact congrArg twoTargetCoordinates (hb e t (two_source_boundary x hx))
  · exact hr

end EdwardsKirbyUniformHandle
