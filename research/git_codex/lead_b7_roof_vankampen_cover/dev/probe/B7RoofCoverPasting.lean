import B7RoofCoverTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

theorem continuous_of_finite_closed_cover {Y Z ι : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [Finite ι] {f : Y → Z} (P : ι → Set Y) (hP : ∀ i, IsClosed (P i))
    (hcov : ∀ x, ∃ i, x ∈ P i) (hcont : ∀ i, ContinuousOn f (P i)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro S hS
  have hex (i : ι) := continuousOn_iff_isClosed.mp (hcont i) S hS
  choose V hc he using hex
  have hh : f ⁻¹' S = ⋃ i, V i ∩ P i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := hcov x
      exact mem_iUnion.mpr ⟨i, he i ▸ (show x ∈ f ⁻¹' S ∩ P i from ⟨hx,hi⟩)⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have h : x ∈ f ⁻¹' S ∩ P i := (he i).symm ▸ hi
      exact h.1
  rw [hh]
  exact isClosed_iUnion_of_finite fun i => (hc i).inter (hP i)

section Motion
variable {Y ι : Type} [TopologicalSpace Y] [Finite ι] {A : Set Y}
variable (P : ι → Set Y) (hcov : ∀ x : ↥A, ∃ i, x.val ∈ P i)
variable (M : ∀ i, C(I × ↥(P i), Y))

def pastedValue (q : I × ↥A) : Y :=
  M (hcov q.2).choose (q.1,⟨q.2.val,(hcov q.2).choose_spec⟩)

variable (agree : ∀ (i j : ι) (t : I) (x : Y) (hi : x ∈ P i) (hj : x ∈ P j),
    M i (t,⟨x,hi⟩) = M j (t,⟨x,hj⟩))

include agree in
theorem pastedValue_on (i : ι) (q : I × ↥A) (hq : q.2.val ∈ P i) :
    pastedValue P hcov M q = M i (q.1,⟨q.2.val,hq⟩) :=
  agree _ _ _ _ (hcov q.2).choose_spec hq

def pasteMotion (closed : ∀ i, IsClosed (P i)) : C(I × ↥A,Y) := by
  refine ⟨pastedValue P hcov M,?_⟩
  let F (i : ι) : Set (I × ↥A) := {q | q.2.val ∈ P i}
  have cv : Continuous (fun q : I × ↥A => q.2.val) := continuous_subtype_val.comp continuous_snd
  apply continuous_of_finite_closed_cover F (fun i => (closed i).preimage cv)
    (fun q => hcov q.2)
  intro i
  rw [continuousOn_iff_continuous_domRestrict]
  let g : ↥(F i) → I × ↥(P i) := fun q => (q.val.1,⟨q.val.2.val,q.property⟩)
  have hg : Continuous g := (continuous_fst.comp continuous_subtype_val).prodMk
    ((cv.comp continuous_subtype_val).subtype_mk _)
  have he : (F i).domRestrict (pastedValue P hcov M) = M i ∘ g :=
    funext fun q => pastedValue_on P hcov M agree i q.val q.property
  rw [he]
  exact (M i).continuous.comp hg

theorem pasteMotion_on (closed : ∀ i, IsClosed (P i)) (i : ι)
    (q : I × ↥A) (hq : q.2.val ∈ P i) :
    pasteMotion P hcov M agree closed q = M i (q.1,⟨q.2.val,hq⟩) :=
  pastedValue_on P hcov M agree i q hq

end Motion

section Two
variable {Y : Type} [TopologicalSpace Y] {A K L : Set Y}
variable (MK : C(I × ↥K,Y)) (ML : C(I × ↥L,Y))

private def twoPiece (K L : Set Y) : Bool → Set Y
  | false => K
  | true => L

omit [TopologicalSpace Y] in
private theorem twoCover (h : A ⊆ K ∪ L) (x : ↥A) :
    ∃ b : Bool, x.val ∈ twoPiece K L b := by
  rcases h x.property with hK | hL
  · exact ⟨false,hK⟩
  · exact ⟨true,hL⟩

private def twoMaps (b : Bool) : C(I × ↥(twoPiece K L b),Y) := by
  cases b
  · exact MK
  · exact ML

private theorem twoAgree (h : ∀ t (x : Y) (hk : x ∈ K) (hl : x ∈ L),
    MK (t,⟨x,hk⟩) = ML (t,⟨x,hl⟩)) :
    ∀ (i j : Bool) (t : I) (x : Y) (hi : x ∈ twoPiece K L i) (hj : x ∈ twoPiece K L j),
      twoMaps MK ML i (t,⟨x,hi⟩) = twoMaps MK ML j (t,⟨x,hj⟩) := by
  intro i j t x hi hj
  cases i <;> cases j
  · rfl
  · exact h _ _ hi hj
  · exact (h _ _ hj hi).symm
  · rfl

variable (h : A ⊆ K ∪ L) (hK : IsClosed K) (hL : IsClosed L)
variable (agree : ∀ t (x : Y) (hk : x ∈ K) (hl : x ∈ L), MK (t,⟨x,hk⟩) = ML (t,⟨x,hl⟩))

def pasteTwo : C(I × ↥A,Y) :=
  pasteMotion _ (twoCover h) (twoMaps MK ML) (twoAgree MK ML agree) (fun b => by cases b; exact hK; exact hL)

theorem pasteTwo_left (t : I) (x : ↥A) (hx : x.val ∈ K) :
    pasteTwo MK ML h hK hL agree (t,x) = MK (t,⟨x.val,hx⟩) :=
  pasteMotion_on _ (twoCover h) (twoMaps MK ML) (twoAgree MK ML agree) _ false (t,x) hx

theorem pasteTwo_right (t : I) (x : ↥A) (hx : x.val ∈ L) :
    pasteTwo MK ML h hK hL agree (t,x) = ML (t,⟨x.val,hx⟩) :=
  pasteMotion_on _ (twoCover h) (twoMaps MK ML) (twoAgree MK ML agree) _ true (t,x) hx

end Two
end Poincare4D.B7RoofCover
