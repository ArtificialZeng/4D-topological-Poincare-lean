module

public import Mathlib.Combinatorics.Hall.Basic

@[expose] public section

/-! Select geometric cancellation pairs from oriented double-point
pairing data without discarding the supplied filling loops. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function
open scoped Classical

/-- A bijection between two doubly covered finite sets induces a matching
of their base points using only edges actually present in the bijection. -/
theorem cdxUltra25B_twoSheet_matching
    {A B : Type*} [Fintype A] [Fintype B] (e : A × Bool ≃ B × Bool) :
    ∃ m : A ≃ B, ∀ a, ∃ b : Bool, (e (a,b)).1 = m a := by
  classical
  let R (a : A) (c : B) : Prop := ∃ b : Bool, (e (a,b)).1 = c
  have hHall : ∀ S : Finset A, S.card ≤ (Finset.univ.filter (fun c => ∃ a ∈ S, R a c)).card := by
    intro S
    let T := Finset.univ.filter (fun c => ∃ a ∈ S, R a c)
    have h := Finset.card_le_card_of_injOn (s := S ×ˢ (Finset.univ : Finset Bool))
      (t := T ×ˢ (Finset.univ : Finset Bool)) e
      (by
        intro p hp
        have hp' := Finset.mem_product.mp hp
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,p.1,hp'.1,p.2,rfl⟩,Finset.mem_univ _⟩)
      e.injective.injOn
    rw [Finset.card_product,Finset.card_product] at h
    simp only [Finset.card_univ,Fintype.card_bool] at h
    exact (show S.card ≤ T.card by omega)
  obtain ⟨f,hf,hR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hHall
  have hc := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_bool] at hc
  have hbij : Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by omega⟩
  exact ⟨Equiv.ofBijective f hbij,hR⟩

/-- A free involution on a finite type admits a two-sheet parametrization,
in which the two sheets are precisely the two members of each orbit. -/
theorem cdxUltra25B_freeInvolution_twoSheets
    {A : Type*} [Fintype A] (s : A → A) (hs : Involutive s)
    (hn : ∀ a, s a ≠ a) :
    ∃ (R : Set A) (e : R × Bool ≃ A),
      ∀ p : R × Bool, e p = if p.2 then s p.1.1 else p.1.1 := by
  classical
  let rank (a : A) : ℕ := (Fintype.equivFin A a).val
  have hr : Injective rank := fun _ _ h => (Fintype.equivFin A).injective (Fin.ext h)
  let R : Set A := {a | rank a < rank (s a)}
  let f (p : R × Bool) : A := if p.2 then s p.1.1 else p.1.1
  have hR (a : R) : rank a.1 < rank (s a.1) := a.2
  have hnotR (a : R) : s a.1 ∉ R := by
    change ¬ rank (s a.1) < rank (s (s a.1))
    rw [hs]
    exact not_lt_of_ge (hR a).le
  have hf : Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    cases b <;> cases d <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at h
    · exact Prod.ext (Subtype.ext h) rfl
    · exact False.elim (hnotR c (h ▸ a.2))
    · exact False.elim (hnotR a (h ▸ c.2))
    · exact Prod.ext (Subtype.ext (hs.injective h)) rfl
  have hsurj : Surjective f := by
    intro a
    have hne : rank a ≠ rank (s a) := fun h => hn a (hr h).symm
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(⟨a,h⟩,false),rfl⟩
    · have ha : s a ∈ R := by
        change rank (s a) < rank (s (s a))
        rwa [hs]
      exact ⟨(⟨s a,ha⟩,true),by exact hs a⟩
  exact ⟨R,Equiv.ofBijective f ⟨hf,hsurj⟩,fun _ => rfl⟩

/-- Given two oriented representatives of every positive and negative
geometric intersection, retain a subfamily of the original opposite
pairs which uses every geometric intersection exactly once. The original
pairing need not commute with the orientation swap. -/
theorem cdxUltra25B_select_orbit_pairs
    {X : Type*} [Fintype X] (sgn : X → ℤ) (s i : X → X)
    (hs : Involutive s) (hsn : ∀ x, s x ≠ x)
    (hss : ∀ x, sgn (s x) = sgn x)
    (hi : Involutive i) (his : ∀ x, sgn (i x) = -sgn x) :
    ∃ A : Set X, (∀ p ∈ A, sgn p = 1) ∧
      (∀ p, sgn p = 1 → ∃! q : A, p = q.1 ∨ p = s q.1) ∧
      (∀ p, sgn p = -1 → ∃! q : A, p = i q.1 ∨ p = s (i q.1)) := by
  classical
  let Pos := {x : X // sgn x = 1}
  let Neg := {x : X // sgn x = -1}
  let sp (p : Pos) : Pos := ⟨s p.1,(hss p.1).trans p.2⟩
  let sn (p : Neg) : Neg := ⟨s p.1,(hss p.1).trans p.2⟩
  let E : Pos ≃ Neg := {
    toFun := fun p => ⟨i p.1,by rw [his,p.2]⟩
    invFun := fun p => ⟨i p.1,by rw [his,p.2]; decide⟩
    left_inv := fun p => Subtype.ext (hi p.1)
    right_inv := fun p => Subtype.ext (hi p.1) }
  obtain ⟨RP,ep,hep⟩ := cdxUltra25B_freeInvolution_twoSheets sp
    (fun p => Subtype.ext (hs p.1)) (fun p h => hsn p.1 (congrArg Subtype.val h))
  obtain ⟨RN,en,hen⟩ := cdxUltra25B_freeInvolution_twoSheets sn
    (fun p => Subtype.ext (hs p.1)) (fun p h => hsn p.1 (congrArg Subtype.val h))
  let e := (ep.trans E).trans en.symm
  obtain ⟨m,hm⟩ := cdxUltra25B_twoSheet_matching e
  choose b hb using hm
  let pick (a : RP) : X := (ep (a,b a)).1
  let A := Set.range pick
  have hpick (a : RP) : sgn (pick a) = 1 := (ep (a,b a)).2
  have hp : ∀ (p : Pos) (a : RP),
      (p.1 = pick a ∨ p.1 = s (pick a)) ↔ (ep.symm p).1 = a := by
    intro p a
    have hflip (c : Bool) : ep (a,!c) = sp (ep (a,c)) := by
      cases c <;> apply Subtype.ext <;> simp [hep,sp]
      exact (hs _).symm
    constructor
    · rintro (h|h)
      · have hp' : p = ep (a,b a) := Subtype.ext h
        rw [hp',ep.symm_apply_apply]
      · have hp' : p = ep (a,!(b a)) := by
          apply Subtype.ext
          rw [hflip]
          exact h
        rw [hp',ep.symm_apply_apply]
    · intro h
      let c := (ep.symm p).2
      have hpair : ep.symm p = (a,c) := Prod.ext h rfl
      have hpc : p = ep (a,c) := by rw [← hpair,ep.apply_symm_apply]
      by_cases hc : c = b a
      · left; rw [hpc,hc]
      · right
        have hcb : c = !(b a) := Bool.eq_not_of_ne hc
        rw [hpc,hcb,hflip]
  have hn : ∀ (p : Neg) (a : RP),
      (p.1 = i (pick a) ∨ p.1 = s (i (pick a))) ↔ (en.symm p).1 = m a := by
    intro p a
    let d := (e (a,b a)).2
    have hd : e (a,b a) = (m a,d) := Prod.ext (hb a) rfl
    have he : E (ep (a,b a)) = en (m a,d) := by
      change en.symm (E (ep (a,b a))) = _ at hd
      rw [← hd,en.apply_symm_apply]
    have hflip (c : Bool) : en (m a,!c) = sn (en (m a,c)) := by
      cases c <;> apply Subtype.ext <;> simp [hen,sn]
      exact (hs _).symm
    constructor
    · rintro (h|h)
      · have hp' : p = en (m a,d) := by
          rw [← he]
          exact Subtype.ext h
        rw [hp',en.symm_apply_apply]
      · have hp' : p = en (m a,!d) := by
          rw [hflip,← he]
          exact Subtype.ext h
        rw [hp',en.symm_apply_apply]
    · intro h
      let c := (en.symm p).2
      have hpair : en.symm p = (m a,c) := Prod.ext h rfl
      have hpc : p = en (m a,c) := by rw [← hpair,en.apply_symm_apply]
      by_cases hc : c = d
      · left; rw [hpc,hc,← he]; rfl
      · right
        have hcd : c = !d := Bool.eq_not_of_ne hc
        rw [hpc,hcd,hflip,← he]
        rfl
  refine ⟨A,?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact hpick a
  · intro p hp1
    let t : Pos := ⟨p,hp1⟩
    let a := (ep.symm t).1
    refine ⟨⟨pick a,⟨a,rfl⟩⟩,(hp t a).mpr rfl,?_⟩
    rintro ⟨q,⟨c,rfl⟩⟩ hq
    exact Subtype.ext (congrArg pick ((hp t c).mp hq).symm)
  · intro p hp1
    let t : Neg := ⟨p,hp1⟩
    let a := m.symm (en.symm t).1
    refine ⟨⟨pick a,⟨a,rfl⟩⟩,(hn t a).mpr (m.apply_symm_apply _).symm,?_⟩
    rintro ⟨q,⟨c,rfl⟩⟩ hq
    have hc : c = a := m.injective (((hn t c).mp hq).symm.trans (m.apply_symm_apply _).symm)
    exact Subtype.ext (congrArg pick hc)

#print axioms cdxUltra25B_twoSheet_matching
#print axioms cdxUltra25B_freeInvolution_twoSheets
#print axioms cdxUltra25B_select_orbit_pairs
end Poincare4DModern.Core
