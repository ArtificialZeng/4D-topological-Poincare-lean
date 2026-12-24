import Submission.P4D.Port436
import Submission.P4D.LocalHandleContract
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.TopIndexHandleDeformation

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The full top handle has no free coordinates: core is the complete source.
Original surjectivity/homeomorphisms are obtained by the accepted theorem. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function
open scoped ContinuousMap

private theorem top_source_set : EdwardsKirbyTopHandle.cube = sourceSet 4 := by
  ext v
  constructor
  · intro h i
    simpa only [radius,ite_eq_left (show side 4 i from i.isLt)] using h i
  · intro h i
    simpa only [radius,ite_eq_left (show side 4 i from i.isLt)] using h i

private theorem top_target_set : EdwardsKirbyTopHandle.cube = targetSet 4 := by
  ext v
  exact ⟨fun h i _ => h i,fun h i => h i i.isLt⟩

def topSourceCoordinates : EdwardsKirbyTopHandle.Q4 ≃ₜ Source 4 := Homeomorph.setCongr top_source_set
def topTargetCoordinates : EdwardsKirbyTopHandle.Q4 ≃ₜ Target 4 := Homeomorph.setCongr top_target_set

private theorem top_attaching (v : EdwardsKirbyTopHandle.Q4) :
    v ∈ EdwardsKirbyTopHandle.boundary ↔ attaching 4 v.val := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,i.isLt,hi⟩
  · rintro ⟨i,_,hi⟩
    exact ⟨i,hi⟩

private def topOriginalEmbeddingCoordinates : EdwardsKirbyTopHandle.Emb4Top ≃ₜ
    {f : C(EdwardsKirbyTopHandle.Q4,EdwardsKirbyTopHandle.Q4) //
      embeddingProperty (ContinuousMap.id _) (fun x => x ∈ EdwardsKirbyTopHandle.boundary)
        (fun x => x ∈ EdwardsKirbyTopHandle.boundary) f} :=
  Homeomorph.subtype (.refl _) (by
    intro f
    change (Injective f ∧ EqOn f id EdwardsKirbyTopHandle.boundary) ↔
      embeddingProperty (ContinuousMap.id _) (fun x => x ∈ EdwardsKirbyTopHandle.boundary)
        (fun x => x ∈ EdwardsKirbyTopHandle.boundary) f
    constructor
    · rintro ⟨hinj,hfix⟩
      exact ⟨hinj,fun x => EdwardsKirbyTopHandle.boundary_preimage_iff ⟨f,hinj,hfix⟩ x,hfix⟩
    · rintro ⟨hinj,_,hfix⟩
      exact ⟨hinj,hfix⟩)

def topEmbeddingCoordinates : EdwardsKirbyTopHandle.Emb4Top ≃ₜ Emb 4 :=
  topOriginalEmbeddingCoordinates.trans (embeddingCoordinates 4 topSourceCoordinates topTargetCoordinates
    (ContinuousMap.id _) (fun x => x ∈ EdwardsKirbyTopHandle.boundary)
    (fun x => x ∈ EdwardsKirbyTopHandle.boundary)
    (fun x => top_attaching x) (fun x => top_attaching x)
    (by intro x; apply Subtype.ext; rfl))

private theorem top_embedding_apply (e : EdwardsKirbyTopHandle.Emb4Top) (x : Source 4) :
    (topEmbeddingCoordinates e).val x = topTargetCoordinates (e.val (topSourceCoordinates.symm x)) := rfl

theorem topEmbeddingCoordinates_inclusion :
    topEmbeddingCoordinates EdwardsKirbyTopHandle.inclusion = inclusionEmbedding 4 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

private theorem top_source_boundary (x : Source 4) (hx : x ∈ sourceBoundary 4) :
    topSourceCoordinates.symm x ∈ EdwardsKirbyTopHandle.boundary := by
  obtain ⟨i,hi⟩ := hx
  refine ⟨i,?_⟩
  change |x.val i| = 1
  simpa only [radius,ite_eq_left (show side 4 i from i.isLt)] using hi

/-- Actual k4 production, not a homeomorphism/onto certificate input. -/
theorem exists_top_localDeformation : Nonempty (LocalDeformation 4) := by
  obtain ⟨P,hi,Ψ,hz,hc,hb,_,hr,_⟩ :=
    EdwardsKirbyTopHandle.exists_top_index_handle_deformation ⊤ (by trivial)
  apply localDeformation_of_native 4 topEmbeddingCoordinates EdwardsKirbyTopHandle.inclusion
    topEmbeddingCoordinates_inclusion P hi Ψ hz
  · intro e x _
    rw [hc e,topEmbeddingCoordinates_inclusion]
    rfl
  · intro e t x hx
    rw [top_embedding_apply,top_embedding_apply,hb e t _ (top_source_boundary x hx),
      e.val.property.2 (top_source_boundary x hx)]
    rfl
  · exact hr

end EdwardsKirbyUniformHandle
