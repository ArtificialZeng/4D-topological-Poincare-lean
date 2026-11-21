import I3UContourComponent

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology

namespace Poincare4D.H1.Handle.I3U

variable {A ι : Type} [TopologicalSpace A]

abbrev IndexedContours (Z : ι → Set A) :=
  Σ i : ι, {C : Set A // ∃ p ∈ Z i, C = connectedComponentIn (Z i) p}

private def contourPairs (Z : ι → Set A) : Set (ι × Set A) :=
  {s | ∃ p ∈ Z s.1, s.2 = connectedComponentIn (Z s.1) p}

private def contourPairsEquiv (Z : ι → Set A) : IndexedContours Z ≃ contourPairs Z where
  toFun s := ⟨(s.1,s.2.val),s.2.property⟩
  invFun s := ⟨s.val.1,⟨s.val.2,s.property⟩⟩
  left_inv := by rintro ⟨i,C,hC⟩; rfl
  right_inv := by rintro ⟨⟨i,C⟩,hC⟩; rfl

/-- Deleting exactly one full connected contour at one index preserves
finiteness and strictly decreases the total number of contours. -/
theorem contour_count_strictly_drops {old new : ι → Set A} {i : ι} {p : A}
    (hp : p ∈ old i) (hFinite : Finite (IndexedContours old))
    (hi : new i = old i \ connectedComponentIn (old i) p)
    (hj : ∀ j, j ≠ i → new j = old j) :
    Finite (IndexedContours new) ∧ Nat.card (IndexedContours new) < Nat.card (IndexedContours old) := by
  classical
  have hPres (j : ι) {x : A} (hx : x ∈ new j) :
      x ∈ old j ∧ connectedComponentIn (new j) x = connectedComponentIn (old j) x := by
    by_cases h : j = i
    · subst j
      rw [hi] at hx ⊢
      exact ⟨hx.1,component_preserved_by_delete hx⟩
    · rw [hj j h] at hx ⊢
      exact ⟨hx,rfl⟩
  have hSub : contourPairs new ⊆ contourPairs old := by
    rintro ⟨j,C⟩ ⟨x,hx,hC⟩
    have h := hPres j hx
    exact ⟨x,h.1,hC.trans h.2⟩
  let c : contourPairs old := ⟨(i,connectedComponentIn (old i) p),p,hp,rfl⟩
  have hMiss : c.val ∉ contourPairs new := by
    rintro ⟨x,hx,hC⟩
    have h := mem_connectedComponentIn hx
    change connectedComponentIn (old i) p = connectedComponentIn (new i) x at hC
    rw [← hC] at h
    exact (show x ∈ old i \ connectedComponentIn (old i) p from hi ▸ hx).2 h
  let _ : Finite (contourPairs old) := Finite.of_equiv _ (contourPairsEquiv old)
  let f : contourPairs new → contourPairs old := fun q => ⟨q.val,hSub q.property⟩
  have hf : Injective f := fun a b h => Subtype.ext (congrArg (fun q : contourPairs old => q.val) h)
  let _ : Finite (contourPairs new) := Finite.of_injective f hf
  let _ : Fintype (contourPairs old) := Fintype.ofFinite _
  let _ : Fintype (contourPairs new) := Fintype.ofFinite _
  have hlt := Fintype.card_lt_of_injective_of_notMem f hf (b := c) (by
    rintro ⟨x,hx⟩
    exact hMiss (congrArg Subtype.val hx ▸ x.property))
  refine ⟨Finite.of_equiv _ (contourPairsEquiv new).symm,?_⟩
  rw [Nat.card_congr (contourPairsEquiv new),Nat.card_congr (contourPairsEquiv old)]
  simpa only [Nat.card_eq_fintype_card] using hlt

end Poincare4D.H1.Handle.I3U
