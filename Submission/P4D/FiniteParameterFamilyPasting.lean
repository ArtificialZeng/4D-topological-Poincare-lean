import Submission.P4D.Port436
import Submission.P4D.ParameterBaseChange
import Submission.P4D.ClosedCoverLocalHomeomorph
import Mathlib.Data.Fintype.Option

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofFiniteParameterPasting

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace Q]

private def carrier (S : Set P) (X : Type*) : Set (P × X) := {z | z.1 ∈ S}

private def carrierHomeomorph (S : Set P) (X : Type*) [TopologicalSpace X] :
    carrier S X ≃ₜ (S × X) where
  toFun z := (⟨z.val.1,z.property⟩,z.val.2)
  invFun z := ⟨(z.1.val,z.2),z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  continuous_invFun := (continuous_fst.subtype_val.prodMk continuous_snd).subtype_mk _

/-- Two genuine closed parameter pieces are glued using closed TARGET descent.
Equality is required on their entire common physical source, including seams. -/
theorem exists_paste_pair (S T : Set P) (hS : IsClosed S) (hT : IsClosed T)
    (hcover : ∀ p, p ∈ S ∨ p ∈ T)
    (f : LashofHandleContract.RegularFamily S M Q)
    (g : LashofHandleContract.RegularFamily T M Q)
    (hjoin : ∀ (p : P) (hs : p ∈ S) (ht : p ∈ T) (x : M),
      f.eval (⟨p,hs⟩,x) = g.eval (⟨p,ht⟩,x)) :
    ∃ F : LashofHandleContract.RegularFamily P M Q,
      (∀ (p : S) (x : M), F.eval (p.val,x) = f.eval (p,x)) ∧
      (∀ (p : T) (x : M), F.eval (p.val,x) = g.eval (p,x)) := by
  classical
  let E : P × M → Q := fun z => if hs : z.1 ∈ S then f.eval (⟨z.1,hs⟩,z.2)
    else g.eval (⟨z.1,(hcover z.1).resolve_left hs⟩,z.2)
  have hleft (p : S) (x : M) : E (p.val,x) = f.eval (p,x) := dite_eq_left p.property
  have hright (p : T) (x : M) : E (p.val,x) = g.eval (p,x) := by
    by_cases hs : p.val ∈ S
    · exact (dite_eq_left hs).trans (hjoin p.val hs p.property x)
    · exact dite_eq_right hs
  have hc : Continuous E := by
    have hu : carrier S M ∪ carrier T M = univ := by
      ext z
      simpa only [mem_union, carrier, mem_ofPred_eq, mem_univ, iff_true] using hcover z.1
    rw [← continuousOn_univ, ← hu]
    apply ContinuousOn.union_of_isClosed
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun z : carrier S M => E z.val)
      have he : (fun z : carrier S M => E z.val) =
          (fun z => f.eval (carrierHomeomorph S M z)) := by
        funext z
        exact hleft ⟨z.val.1,z.property⟩ z.val.2
      rw [he]
      exact f.eval.continuous.comp (carrierHomeomorph S M).continuous
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun z : carrier T M => E z.val)
      have he : (fun z : carrier T M => E z.val) =
          (fun z => g.eval (carrierHomeomorph T M z)) := by
        funext z
        exact hright ⟨z.val.1,z.property⟩ z.val.2
      rw [he]
      exact g.eval.continuous.comp (carrierHomeomorph T M).continuous
    · exact hS.preimage continuous_fst
    · exact hT.preimage continuous_fst
  let F : LashofHandleContract.RegularFamily P M Q := {
    eval := ⟨E,hc⟩
    regular := by
      apply LashofRegularTimePasting.localHomeomorph_of_closed_cover
        (fun z : P × M => (z.1,E z)) (continuous_fst.prodMk hc)
        (carrier S Q) (carrier T Q) (hS.preimage continuous_fst)
        (hT.preimage continuous_fst) (fun z => hcover z.1)
      · have he : LashofRegularTimePasting.preimageRestriction
            (fun z : P × M => (z.1,E z)) (carrier S Q) =
            (fun z : carrier S M =>
              (carrierHomeomorph S Q).symm (f.total (carrierHomeomorph S M z))) := by
          funext z
          apply Subtype.ext
          exact Prod.ext rfl (hleft ⟨z.val.1,z.property⟩ z.val.2)
        rw [he]
        exact (carrierHomeomorph S Q).symm.isLocalHomeomorph.comp
          (f.regular.comp (carrierHomeomorph S M).isLocalHomeomorph)
      · have he : LashofRegularTimePasting.preimageRestriction
            (fun z : P × M => (z.1,E z)) (carrier T Q) =
            (fun z : carrier T M =>
              (carrierHomeomorph T Q).symm (g.total (carrierHomeomorph T M z))) := by
          funext z
          apply Subtype.ext
          exact Prod.ext rfl (hright ⟨z.val.1,z.property⟩ z.val.2)
        rw [he]
        exact (carrierHomeomorph T Q).symm.isLocalHomeomorph.comp
          (g.regular.comp (carrierHomeomorph T M).isLocalHomeomorph) }
  exact ⟨F,hleft,hright⟩

private theorem finite_pasting (ι : Type*) [Finite ι] :
    ∀ {P : Type*} [TopologicalSpace P] (S : ι → Set P)
      (_hS : ∀ i, IsClosed (S i)) (_hcover : ∀ p, ∃ i, p ∈ S i)
      (f : ∀ i, LashofHandleContract.RegularFamily (S i) M Q),
      (∀ i j p (hi : p ∈ S i) (hj : p ∈ S j) (x : M),
        (f i).eval (⟨p,hi⟩,x) = (f j).eval (⟨p,hj⟩,x)) →
      ∃ F : LashofHandleContract.RegularFamily P M Q,
        ∀ i (p : S i) (x : M), F.eval (p.val,x) = (f i).eval (p,x) := by
  classical
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro P _ S hS hcover f hjoin
    obtain ⟨F,hF⟩ := ih (fun i => S (e i)) (fun i => hS (e i))
      (fun p => by obtain ⟨j,hj⟩ := hcover p; exact ⟨e.symm j,by simpa using hj⟩)
      (fun i => f (e i)) (fun i j => hjoin (e i) (e j))
    refine ⟨F,?_⟩
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact hF j
  | h_empty =>
    intro P _ S _ hcover _ _
    have hp (p : P) : False := by obtain ⟨i,_⟩ := hcover p; exact PEmpty.elim i
    exact ⟨{ eval := ⟨fun z => False.elim (hp z.1),
               continuous_iff_continuousAt.mpr (fun z => False.elim (hp z.1))⟩
             regular := fun z => False.elim (hp z.1) },fun i => PEmpty.elim i⟩
  | @h_option ι _ ih =>
    intro P _ S hS hcover f hjoin
    let T : Set P := ⋃ i, S (some i)
    let A : ι → Set T := fun i => {p | p.val ∈ S (some i)}
    let r (i : ι) : C(A i,S (some i)) :=
      ⟨fun p => ⟨p.val.val,p.property⟩,
        (continuous_subtype_val.subtype_val).subtype_mk _⟩
    let g (i : ι) := (f (some i)).reparam (r i)
    obtain ⟨G,hG⟩ := ih A (fun i => (hS (some i)).preimage continuous_subtype_val)
      (fun p => by obtain ⟨i,hi⟩ := mem_iUnion.mp p.property; exact ⟨i,hi⟩)
      g (fun i j p hi hj x => hjoin (some i) (some j) p.val hi hj x)
    have hT : IsClosed T := isClosed_iUnion_of_finite (fun i => hS (some i))
    have hcov : ∀ p, p ∈ S none ∨ p ∈ T := by
      intro p
      obtain ⟨i,hi⟩ := hcover p
      cases i with
      | none => exact Or.inl hi
      | some i => exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
    have hseam : ∀ p (hs : p ∈ S none) (ht : p ∈ T) (x : M),
        (f none).eval (⟨p,hs⟩,x) = G.eval (⟨p,ht⟩,x) := by
      intro p hs ht x
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      exact (hjoin none (some i) p hs hi x).trans
        (hG i ⟨⟨p,ht⟩,hi⟩ x).symm
    obtain ⟨F,hF0,hFT⟩ := exists_paste_pair (S none) T (hS none) hT hcov (f none) G hseam
    refine ⟨F,?_⟩
    intro i p x
    cases i with
    | none => exact hF0 p x
    | some i =>
      exact (hFT ⟨p.val,mem_iUnion.mpr ⟨i,p.property⟩⟩ x).trans
        (hG i ⟨⟨p.val,mem_iUnion.mpr ⟨i,p.property⟩⟩,p.property⟩ x)

/-- Finite closed parameter pasting produces genuine total regularity, retaining
the exact evaluation of each piece on its whole common physical source M. -/
theorem exists_paste_finite {ι : Type*} [Finite ι] (S : ι → Set P)
    (hS : ∀ i, IsClosed (S i)) (hcover : ∀ p, ∃ i, p ∈ S i)
    (f : ∀ i, LashofHandleContract.RegularFamily (S i) M Q)
    (hjoin : ∀ i j p (hi : p ∈ S i) (hj : p ∈ S j) (x : M),
      (f i).eval (⟨p,hi⟩,x) = (f j).eval (⟨p,hj⟩,x)) :
    ∃ F : LashofHandleContract.RegularFamily P M Q,
      ∀ i (p : S i) (x : M), F.eval (p.val,x) = (f i).eval (p,x) :=
  finite_pasting ι S hS hcover f hjoin

/-- A chosen actual pasted family, with its total local homeomorphism supplied
by the producer rather than assumed by a downstream consumer. -/
def pasteFinite {ι : Type*} [Finite ι] (S : ι → Set P)
    (hS : ∀ i, IsClosed (S i)) (hcover : ∀ p, ∃ i, p ∈ S i)
    (f : ∀ i, LashofHandleContract.RegularFamily (S i) M Q)
    (hjoin : ∀ i j p (hi : p ∈ S i) (hj : p ∈ S j) (x : M),
      (f i).eval (⟨p,hi⟩,x) = (f j).eval (⟨p,hj⟩,x)) :
    LashofHandleContract.RegularFamily P M Q :=
  (exists_paste_finite S hS hcover f hjoin).choose

theorem pasteFinite_eval {ι : Type*} [Finite ι] (S : ι → Set P)
    (hS : ∀ i, IsClosed (S i)) (hcover : ∀ p, ∃ i, p ∈ S i)
    (f : ∀ i, LashofHandleContract.RegularFamily (S i) M Q)
    (hjoin : ∀ i j p (hi : p ∈ S i) (hj : p ∈ S j) (x : M),
      (f i).eval (⟨p,hi⟩,x) = (f j).eval (⟨p,hj⟩,x))
    (i : ι) (p : S i) (x : M) :
    (pasteFinite S hS hcover f hjoin).eval (p.val,x) = (f i).eval (p,x) :=
  (exists_paste_finite S hS hcover f hjoin).choose_spec i p x

/-- The actual finite union version includes an empty union. It is the parameter
space of a finite already-processed collection of closed cells and front faces. -/
theorem exists_paste_on_union {ι : Type*} [Finite ι] (S : ι → Set P)
    (hS : ∀ i, IsClosed (S i))
    (f : ∀ i, LashofHandleContract.RegularFamily (S i) M Q)
    (hjoin : ∀ i j p (hi : p ∈ S i) (hj : p ∈ S j) (x : M),
      (f i).eval (⟨p,hi⟩,x) = (f j).eval (⟨p,hj⟩,x)) :
    ∃ F : LashofHandleContract.RegularFamily (⋃ i, S i) M Q,
      ∀ i (p : S i) (x : M),
        F.eval (⟨p.val,mem_iUnion.mpr ⟨i,p.property⟩⟩,x) = (f i).eval (p,x) := by
  let T : Set P := ⋃ i, S i
  let A : ι → Set T := fun i => {p | p.val ∈ S i}
  let r (i : ι) : C(A i,S i) :=
    ⟨fun p => ⟨p.val.val,p.property⟩,
      (continuous_subtype_val.subtype_val).subtype_mk _⟩
  let g (i : ι) := (f i).reparam (r i)
  obtain ⟨F,hF⟩ := exists_paste_finite A
    (fun i => (hS i).preimage continuous_subtype_val)
    (fun p => by obtain ⟨i,hi⟩ := mem_iUnion.mp p.property; exact ⟨i,hi⟩)
    g (fun i j p hi hj x => hjoin i j p.val hi hj x)
  exact ⟨F,fun i p x => hF i ⟨⟨p.val,mem_iUnion.mpr ⟨i,p.property⟩⟩,p.property⟩ x⟩

end LashofFiniteParameterPasting
