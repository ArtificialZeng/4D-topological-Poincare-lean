import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_18_LocallyFiniteDriver4D

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Topology

set_option maxHeartbeats 1200000 in
/-- Finite-incidence globalization of a room-local finite-family operation.
The exact pointwise inside/outside partition of each cap is preserved.
Only a finite collection can meet a precompact room, and changes in
disjoint rooms do not affect any previously completed restriction. -/
theorem cdxS2P2_finite_room_local_to_global
    {H A X M : Type} [TopologicalSpace M] [Countable H]
    (Y : A → Type) (eval : ∀ a, Y a → X → M)
    (R : H → Set M) (hRpw : Pairwise fun h j => Disjoint (R h) (R j))
    (hRlf : LocallyFinite R) (hRc : ∀ h, IsCompact (closure (R h)))
    (initial : ∀ a, Y a)
    (hIcpt : ∀ a, IsCompact (range (eval a (initial a))))
    (hIlf : LocallyFinite fun a => range (eval a (initial a)))
    (hIpw : Pairwise fun a b => Disjoint (range (eval a (initial a))) (range (eval b (initial b))))
    (P : ∀ a, Y a → Prop) (hIP : ∀ a, P a (initial a))
    (Done : H → ∀ a, Y a → Prop)
    (hEmptyDone : ∀ h a y, Disjoint (range (eval a y)) (R h) → Done h a y)
    (hSameDone : ∀ h a y y', (∀ x, eval a y x ∈ R h ↔ eval a y' x ∈ R h) →
      (∀ x, eval a y x ∈ R h → eval a y' x = eval a y x) →
      Done h a y → Done h a y')
    (hLocal : ∀ (h : H) (J : Finset A) (C : ∀ a : {a // a ∈ J}, Y a.1),
      (∀ a, P a.1 (C a)) →
      Pairwise (fun a b => Disjoint (range (eval a.1 (C a))) (range (eval b.1 (C b)))) →
      ∃ C' : ∀ a : {a // a ∈ J}, Y a.1,
        (∀ a, P a.1 (C' a)) ∧
        Pairwise (fun a b => Disjoint (range (eval a.1 (C' a))) (range (eval b.1 (C' b)))) ∧
        (∀ a, Done h a.1 (C' a)) ∧
        (∀ a x, eval a.1 (C a) x ∉ R h → eval a.1 (C' a) x = eval a.1 (C a) x) ∧
        (∀ a x, eval a.1 (C a) x ∈ R h → eval a.1 (C' a) x ∈ R h)) :
    ∃ C : ∀ a, Y a,
      (∀ a, P a (C a)) ∧
      Pairwise (fun a b => Disjoint (range (eval a (C a))) (range (eval b (C b)))) ∧
      (∀ h a, Done h a (C a)) ∧
      (∀ h a x, eval a (initial a) x ∈ R h ↔ eval a (C a) x ∈ R h) ∧
      (∀ a x, (∀ h, eval a (initial a) x ∉ R h) → eval a (C a) x = eval a (initial a) x) := by
  classical
  let Active (a : A) : Finset H :=
    ((hRlf.finite_nonempty_inter_compact (hIcpt a)).toFinset)
  let Ind (h : H) : Finset A :=
    ((hIlf.finite_nonempty_inter_compact (hRc h)).toFinset)
  let P' (a : A) (C : Y a) : Prop := P a C ∧
    (∀ h x, eval a (initial a) x ∈ R h ↔ eval a C x ∈ R h) ∧
    (∀ x, (∀ h, eval a (initial a) x ∉ R h) → eval a C x = eval a (initial a) x)
  let Q (a b : A) (C : Y a) (C' : Y b) : Prop :=
    a ≠ b → Disjoint (range (eval a C)) (range (eval b C'))
  have hLocal' (h : H) (C : ∀ a, Y a)
      (hP : ∀ a, P' a (C a)) (hQ : ∀ a b, Q a b (C a) (C b)) :
      ∃ C' : ∀ a, Y a, (∀ a, P' a (C' a)) ∧
        (∀ a b, Q a b (C' a) (C' b)) ∧
        (∀ a, Done h a (C' a)) ∧
        (∀ j, j ≠ h → ∀ a, Done j a (C a) → Done j a (C' a)) ∧
        (∀ a, h ∉ Active a → C' a = C a) := by
    -- Use the exact open-room incidence list, a subset of the finite closure incidence list.
    let J : Finset A := (Ind h).filter fun a => (range (eval a (initial a)) ∩ R h).Nonempty
    have hJ (a : A) : a ∈ J ↔ (range (eval a (initial a)) ∩ R h).Nonempty := by
      simp only [J,Finset.mem_filter]
      refine ⟨fun hh => hh.2,fun hh => ⟨?_,hh⟩⟩
      change a ∈ (hIlf.finite_nonempty_inter_compact (hRc h)).toFinset
      rw [Set.Finite.mem_toFinset]
      exact hh.mono (inter_subset_inter_right _ subset_closure)
    have hJnow (a : A) : a ∈ J ↔ (range (eval a (C a)) ∩ R h).Nonempty := by
      rw [hJ]
      constructor
      · rintro ⟨_,⟨x,rfl⟩,hx⟩
        exact ⟨_,mem_range_self x,((hP a).2.1 h x).mp hx⟩
      · rintro ⟨_,⟨x,rfl⟩,hx⟩
        exact ⟨_,mem_range_self x,((hP a).2.1 h x).mpr hx⟩
    obtain ⟨L,hLP,hLpw,hLD,hLout,hLin⟩ := hLocal h J (fun a => C a.1)
      (fun a => (hP a.1).1)
      (fun a b hne => hQ a.1 b.1 (fun he => hne (Subtype.ext he)))
    let C' (a : A) : Y a := if ha : a ∈ J then L ⟨a,ha⟩ else C a
    have hIf (a : A) (ha : a ∈ J) : C' a = L ⟨a,ha⟩ := by simp [C',ha]
    have hElse (a : A) (ha : a ∉ J) : C' a = C a := by simp [C',ha]
    have hOut (a : A) (x : X) (hx : eval a (C a) x ∉ R h) :
        eval a (C' a) x = eval a (C a) x := by
      by_cases ha : a ∈ J
      · rw [hIf a ha]; exact hLout ⟨a,ha⟩ x hx
      · rw [hElse a ha]
    have hIn (a : A) (x : X) (hx : eval a (C a) x ∈ R h) : eval a (C' a) x ∈ R h := by
      by_cases ha : a ∈ J
      · rw [hIf a ha]; exact hLin ⟨a,ha⟩ x hx
      · rwa [hElse a ha]
    have hMem (j : H) (a : A) (x : X) : eval a (C a) x ∈ R j ↔ eval a (C' a) x ∈ R j := by
      by_cases hx : eval a (C a) x ∈ R h
      · by_cases hj : j = h
        · subst j; exact ⟨fun _ => hIn a x hx,fun _ => hx⟩
        · have hD := hRpw hj
          exact ⟨fun hjx => (disjoint_left.mp hD hjx hx).elim,
            fun hjx => (disjoint_left.mp hD hjx (hIn a x hx)).elim⟩
      · rw [hOut a x hx]
    have hSame (j : H) (hj : j ≠ h) (a : A) (x : X) (hx : eval a (C a) x ∈ R j) :
        eval a (C' a) x = eval a (C a) x :=
      hOut a x (fun hy => disjoint_left.mp (hRpw hj) hx hy)
    refine ⟨C',?_,?_,?_,fun j hj a hd => hSameDone j a _ _ (hMem j a) (hSame j hj a) hd,?_⟩
    · intro a
      refine ⟨?_,fun j x => ((hP a).2.1 j x).trans (hMem j a x),?_⟩
      · by_cases ha : a ∈ J
        · rw [hIf a ha]; exact hLP ⟨a,ha⟩
        · rw [hElse a ha]; exact (hP a).1
      · intro x hx
        have hn : eval a (C a) x ∉ R h := fun hy => hx h (((hP a).2.1 h x).mpr hy)
        exact (hOut a x hn).trans ((hP a).2.2 x hx)
    · intro a b hab
      by_cases ha : a ∈ J <;> by_cases hb : b ∈ J
      · rw [hIf a ha,hIf b hb]
        have hne : (⟨a,ha⟩ : {a // a ∈ J}) ≠ ⟨b,hb⟩ := fun he =>
          hab (congrArg (fun q : {a // a ∈ J} => q.1) he)
        exact hLpw hne
      · rw [hElse b hb]
        rw [disjoint_left]
        rintro _ ⟨x,rfl⟩ ⟨y,he⟩
        have hy : eval b (C b) y ∉ R h :=
          fun hm => hb ((hJnow b).mpr ⟨_,mem_range_self y,hm⟩)
        have hx : eval a (C a) x ∉ R h := fun hm => hy (he ▸ hIn a x hm)
        exact disjoint_left.mp (hQ a b hab) ⟨x,(hOut a x hx).symm⟩ ⟨y,he⟩
      · rw [hElse a ha]
        rw [disjoint_left]
        rintro _ ⟨x,rfl⟩ ⟨y,he⟩
        have hx : eval a (C a) x ∉ R h :=
          fun hm => ha ((hJnow a).mpr ⟨_,mem_range_self x,hm⟩)
        have hy : eval b (C b) y ∉ R h := fun hm => hx (he ▸ hIn b y hm)
        exact disjoint_left.mp (hQ a b hab) (mem_range_self x) ⟨y,(hOut b y hy).symm.trans he⟩
      · rw [hElse a ha,hElse b hb]
        exact hQ a b hab
    · intro a
      by_cases ha : a ∈ J
      · rw [hIf a ha]; exact hLD ⟨a,ha⟩
      · rw [hElse a ha]
        apply hEmptyDone h a
        exact disjoint_left.mpr (fun x hx hy => ha ((hJnow a).mpr ⟨x,hx,hy⟩))
    · intro a ha
      apply hElse a
      intro hh
      apply ha
      change h ∈ (hRlf.finite_nonempty_inter_compact (hIcpt a)).toFinset
      rw [Set.Finite.mem_toFinset]
      exact ((hJ a).mp hh).mono (by rw [inter_comm])
  obtain ⟨C,hP,hQ,hD⟩ := cdxS2P2_countable_room_driver Y Active P' Q Done initial
    (fun a => ⟨hIP a,fun _ _ => Iff.rfl,fun _ _ => rfl⟩)
    (fun a b hne => hIpw hne) hLocal'
  exact ⟨C,fun a => (hP a).1,hQ,hD,fun h a x => (hP a).2.1 h x,fun a => (hP a).2.2⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_finite_room_local_to_global
