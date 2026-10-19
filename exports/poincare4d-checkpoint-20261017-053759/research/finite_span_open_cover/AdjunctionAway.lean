import Poincare4D.AdjunctionOffTrace

/-! The untouched child complement in an actual adjunction has singleton
quotient classes even when the other attaching map is not injective. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SpanOpenCover.Away
open Set Topology Function
open DifferentialGeometry.Topology
variable {A B P : Type*}

private def indicator (i : A → B) (f : A → P)
    (S : Set (AdjunctionOffTrace.CellAway i)) : AdjunctionSpace i f → Prop :=
  Quot.lift (Sum.elim (fun b=>b∈Subtype.val '' S) (fun _=>False)) (by
    have hz (a : A) : ¬i a∈Subtype.val '' S := by
      rintro ⟨p,_,hp⟩
      exact p.property ⟨a,hp.symm⟩
    rintro _ _ ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact propext ⟨fun h=>(hz a h).elim,False.elim⟩
    · exact (propext ⟨fun h=>(hz a h).elim,False.elim⟩).symm)

theorem preimage_image_cellAwayMap (i : A → B) (f : A → P)
    (S : Set (AdjunctionOffTrace.CellAway i)) :
    adjunctionMk i f ⁻¹' (AdjunctionOffTrace.cellAwayMap i f '' S)=
      Sum.inl '' (Subtype.val '' S) := by
  ext z
  constructor
  · rintro ⟨p,hp,he⟩
    have hm : indicator i f S (adjunctionMk i f z) := by
      rw [←he]
      exact ⟨p,hp,rfl⟩
    cases z with
    | inl b=>exact ⟨b,hm,rfl⟩
    | inr p=>exact hm.elim
  · rintro ⟨b,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p,hp,rfl⟩

theorem injective_cellAwayMap (i : A → B) (f : A → P) :
    Injective (AdjunctionOffTrace.cellAwayMap i f) := by
  intro p q h
  have hm : indicator i f ({p} : Set (AdjunctionOffTrace.CellAway i))
      (AdjunctionOffTrace.cellAwayMap i f q) := by
    rw [←h]
    exact ⟨p,mem_singleton _,rfl⟩
  change q.val∈Subtype.val '' ({p} : Set (AdjunctionOffTrace.CellAway i)) at hm
  obtain ⟨r,hr,he⟩:=hm
  have hrp:r=p:=mem_singleton_iff.mp hr
  subst r
  exact Subtype.ext he

variable [TopologicalSpace B] [TopologicalSpace P]

theorem isOpenMap_cellAwayMap (i : A → B) (f : A → P)
    (hi : IsClosed (range i)) : IsOpenMap (AdjunctionOffTrace.cellAwayMap i f) := by
  intro S hS
  apply (isQuotientMap_adjunctionMk i f).isCoinducing.isOpen_preimage.mp
  rw [preimage_image_cellAwayMap]
  exact isOpenMap_inl _ (hi.isOpen_compl.isOpenMap_subtype_val S hS)

theorem isOpenEmbedding_cellAwayMap (i : A → B) (f : A → P)
    (hi : IsClosed (range i)) : IsOpenEmbedding (AdjunctionOffTrace.cellAwayMap i f) :=
  .of_continuous_injective_isOpenMap (AdjunctionOffTrace.continuous_cellAwayMap i f)
    (injective_cellAwayMap i f) (isOpenMap_cellAwayMap i f hi)

end Poincare4D.SpanOpenCover.Away
