import FirstChangeWords
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology
open Poincare4D.IdealDesign DS045CantorGapIntervals
open Poincare4D.BingShrinking.Whitehead (Ambient)
variable {P : List Bool → Set (List Step)}

def wordPiece (P : List Bool → Set (List Step)) (e : List Bool) : Set Ambient := ⋃ p ∈ P e, piece4 e p

theorem wordPiece_compact (hP : IsPathDesign P) (e : List Bool) : IsCompact (wordPiece P e) :=
  (hP.finite e).isCompact_biUnion (fun p _ => isCompact_piece4 e p)

theorem wordPiece_core (e : List Bool) : wordPiece P e ⊆ coreU := by
  rintro x hx
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.1 hx
  exact piece4_subset_coreU e p hx

theorem wordPiece_height (e : List Bool) {x : Ambient} (hx : x ∈ wordPiece P e) : x.2.1 ∈ cellN e := by
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.1 hx
  exact hx.2

theorem piece_prefix (hP : IsPathDesign P) (e w : List Bool) {p : List Step}
    (hp : p ∈ P (e++w)) {x : Ambient} (hx : x ∈ piece4 (e++w) p) : x ∈ wordPiece P e := by
  induction w generalizing e p with
  | nil => exact mem_iUnion₂.2 ⟨p,by simpa using hp,by simpa using hx⟩
  | cons d w ih =>
    have hp' : p ∈ P ((e++[d])++w) := by simpa using hp
    have hx' : x ∈ piece4 ((e++[d])++w) p := by simpa using hx
    obtain ⟨p',hp',hx'⟩ := mem_iUnion₂.1 (ih (e++[d]) hp' hx')
    obtain ⟨p0,hp0,hs⟩ := piece4_concat_subset hP e d hp'
    exact mem_iUnion₂.2 ⟨p0,hp0,hs hx'⟩

theorem stage_piece_interior (hP : IsPathDesign P) {e : List Bool} {p : List Step}
    (hp : p ∈ P e) {x : Ambient} (hx : x ∈ piece4 e p)
    (hn : x ∈ stage4 P (e.length+1)) : x ∈ interior (piece4 e p) := by
  letI : Finite ↥(stageIdx P e.length) := (finite_stageIdx hP e.length).to_subtype
  let T : ↥(stageIdx P e.length) → Set Ambient := fun i => piece4 i.1.1 i.1.2
  have hc : ∀ i, IsClosed (T i) := fun i => (isCompact_piece4 _ _).isClosed
  have hd : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    apply piece4_disjoint hP (i.2.1.trans j.2.1.symm) i.2.2 j.2.2
    by_contra h
    push_neg at h
    exact hij (Subtype.ext (Prod.ext h.1 h.2))
  have hu : (⋃ i, T i) = stage4 P e.length := by
    ext y
    simp only [mem_iUnion,T,mem_stage4]
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i.1.1,i.2.1,i.1.2,i.2.2,hi⟩
    · rintro ⟨e',he',p',hp',hy⟩; exact ⟨⟨(e',p'),he',hp'⟩,hy⟩
  apply interior_piece_of_interior_union T hc hd ⟨(e,p),rfl,hp⟩ hx
  rw [hu]
  exact stage4_succ_subset_interior hP _ hn

theorem wordPiece_interior_next (hP : IsPathDesign P) {e : List Bool} {x : Ambient}
    (hx : x ∈ wordPiece P e) (hn : x ∈ stage4 P (e.length+1)) : x ∈ interior (wordPiece P e) := by
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.1 hx
  exact interior_mono (fun y hy => mem_iUnion₂.2 ⟨p,hp,hy⟩) (stage_piece_interior hP hp hx hn)

theorem piece_saturated {Q : Type} [MetricSpace Q] (hP : IsPathDesign P)
    (π : Ambient → Q) (hπ : IsStepOneMap P π) {e : List Bool} {p : List Step} (hp : p ∈ P e) :
    π ⁻¹' (π '' piece4 e p) = piece4 e p := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    rcases (hπ.2.2.2 y x).1 he with h | h
    · exact h ▸ hy
    · obtain ⟨e',p',he',hp',hy',hx'⟩ := h e.length
      have heq : e' = e ∧ p' = p := by
        by_contra hh
        have hn : e' ≠ e ∨ p' ≠ p := by tauto
        exact Set.disjoint_left.1 (piece4_disjoint hP he' hp' hp hn) hy' hy
      rcases heq with ⟨rfl,rfl⟩
      exact hx'
  · exact fun hx => ⟨x,hx,rfl⟩

theorem wordPiece_saturated {Q : Type} [MetricSpace Q] (hP : IsPathDesign P)
    (π : Ambient → Q) (hπ : IsStepOneMap P π) (e : List Bool) :
    π ⁻¹' (π '' wordPiece P e) = wordPiece P e := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨p,hp,hy⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨p,hp,(Set.ext_iff.1 (piece_saturated hP π hπ hp) x).1 ⟨y,hy,he⟩⟩
  · exact fun hx => ⟨x,hx,rfl⟩
end Poincare4D.AnnularLayers
