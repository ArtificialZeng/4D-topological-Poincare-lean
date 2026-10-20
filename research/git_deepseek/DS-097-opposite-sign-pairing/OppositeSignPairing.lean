import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Pairing opposite signed points from a vanishing signed sum

This file contains the finite combinatorial implication used by the
signed-meeting pairing stage of the Whitney construction.  If a finite type
`I` is equipped with signs in `{1, -1}` whose signed sum is zero, then there is
a fixed-point-free involutive equivalence `σ` of `I` that sends every point to
a point of the opposite sign.

The theorem assumes no desired pairing, no cardinality equality, and no
nonempty instance: the pairing is produced from the vanishing signed sum, and
the empty type is a valid instance.  Nothing here defines a geometric
intersection sign, proves a geometric intersection number is zero, produces
Whitney disks, or proves a geometric statement.
-/

namespace Poincare4D.OppositeSignPairing

open Finset

variable {I : Type*} [Fintype I]

/-- If every sign is `±1` and the signed sum over a finite type vanishes, then
there is a fixed-point-free involutive equivalence reversing every sign.

The positive and negative subtypes are related by
`Fintype.equivOfCardEq`; the numerical input for the equal cardinality is the
vanishing of the signed sum.  The resulting involution swaps the two sorts. -/
theorem exists_opposite_sign_pairing
    (sign : I → ℤ)
    (hsign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hzero : ∑ i, sign i = 0) :
    ∃ σ : I ≃ I,
      Function.Involutive σ ∧
      (∀ i, σ i ≠ i) ∧ (∀ i, sign (σ i) = -sign i) := by
  classical
  -- The positive and negative parts of `I`.
  let P : Finset I := univ.filter fun i => sign i = 1
  let N : Finset I := univ.filter fun i => sign i = -1
  have hP : (∑ i, (if sign i = 1 then (1 : ℤ) else 0)) = (P.card : ℤ) := by
    simp [P]
  have hN : (∑ i, (if sign i = -1 then (1 : ℤ) else 0)) = (N.card : ℤ) := by
    simp [N]
  -- The signed sum is the difference of the two cardinalities.
  have hsum : (∑ i, sign i) = (P.card : ℤ) - (N.card : ℤ) := by
    calc
      (∑ i, sign i)
          = ∑ i, ((if sign i = 1 then (1 : ℤ) else 0) -
                  (if sign i = -1 then (1 : ℤ) else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rcases hsign i with h | h <;> simp [h]
      _ = (∑ i, (if sign i = 1 then (1 : ℤ) else 0)) -
            (∑ i, (if sign i = -1 then (1 : ℤ) else 0)) := by
            rw [Finset.sum_sub_distrib]
      _ = (P.card : ℤ) - (N.card : ℤ) := by rw [hP, hN]
  have hcard : P.card = N.card := by
    have hz : (P.card : ℤ) = (N.card : ℤ) := by omega
    exact_mod_cast hz
  -- Equal finite cardinalities give an equivalence between the two sorts.
  let e : {i // sign i = 1} ≃ {i // sign i = -1} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simpa [P, N] using hcard)
  -- Swap the two sorts using `e` in one direction and `e.symm` in the other.
  let f : I → I := fun i =>
    if h : sign i = 1 then
      (e ⟨i, h⟩ : {i // sign i = -1}).1
    else
      (e.symm ⟨i, (hsign i).resolve_left h⟩ : {i // sign i = 1}).1
  -- The swap reverses the sign.
  have hf_sign : ∀ i, sign (f i) = -sign i := by
    intro i
    by_cases h : sign i = 1
    · have hneg : sign (f i) = -1 := by
        dsimp only [f]
        rw [dite_eq_left h]
        exact (e ⟨i, h⟩).2
      simp [hneg, h]
    · have hneg : sign (f i) = 1 := by
        dsimp only [f]
        rw [dite_eq_right h]
        exact (e.symm ⟨i, (hsign i).resolve_left h⟩).2
      have hi : sign i = -1 := (hsign i).resolve_left h
      simp [hneg, hi]
  -- The swap is an involution.
  have hf_invol : Function.Involutive f := by
    intro i
    by_cases h : sign i = 1
    · have hfi : f i = (e ⟨i, h⟩ : {i // sign i = -1}).1 := by
        dsimp only [f]
        rw [dite_eq_left h]
      have hnot : ¬ sign (f i) = 1 := by
        rw [hfi]
        have hneg := (e ⟨i, h⟩).2
        omega
      have harg :
          (⟨f i, (hsign (f i)).resolve_left hnot⟩ : {i // sign i = -1}) =
            e ⟨i, h⟩ := by
        apply Subtype.ext
        exact hfi
      dsimp only [f]
      rw [dite_eq_right hnot, harg, e.symm_apply_apply]
    · have hi : sign i = -1 := (hsign i).resolve_left h
      have hfi : f i = (e.symm ⟨i, hi⟩).1 := by
        dsimp only [f]
        rw [dite_eq_right h]
      have hpos : sign (f i) = 1 := by
        rw [hfi]
        exact (e.symm ⟨i, hi⟩).2
      have harg : (⟨f i, hpos⟩ : {i // sign i = 1}) = e.symm ⟨i, hi⟩ := by
        apply Subtype.ext
        exact hfi
      dsimp only [f]
      rw [dite_eq_left hpos, harg, e.apply_symm_apply]
  -- Package the involution as an equivalence with itself as inverse.
  let σ : I ≃ I :=
    { toFun := f
      invFun := f
      left_inv := hf_invol
      right_inv := hf_invol }
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro i
    exact hf_invol i
  · intro i hfix
    have hfi : f i = i := hfix
    have hs := hf_sign i
    rw [hfi] at hs
    rcases hsign i with h | h <;> omega
  · intro i
    exact hf_sign i

end Poincare4D.OppositeSignPairing
