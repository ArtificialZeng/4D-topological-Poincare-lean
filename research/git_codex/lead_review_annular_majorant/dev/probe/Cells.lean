import IdealStages
noncomputable section
set_option autoImplicit false
open Set
open Poincare4D.IdealDesign
open DS045CantorGapIntervals
namespace Review
-- Strict height nesting used in the frontier claim.
theorem cell_child_strict (e : List Bool) (d : Bool) :
    cellN (e ++ [d]) ⊆ Ioo (wordMap e 0 - cellPad e.length)
      (wordMap e 1 + cellPad e.length) := by
  intro t ht
  have hlen : (e ++ [d]).length = e.length + 1 := by simp
  have hpad : cellPad (e.length + 1) < cellPad e.length := by
    unfold cellPad
    rw [pow_succ]
    have hpos : 0 < (1 / 3 : ℝ) ^ e.length := by positivity
    nlinarith
  have h0 : wordMap e 0 ≤ wordMap (e ++ [d]) 0 := by
    rw [wordMap_append]
    refine wordMap_mono e ?_
    rw [wordMap_cons_eq]
    cases d <;> norm_num [wordMap]
  have h1 : wordMap (e ++ [d]) 1 ≤ wordMap e 1 := by
    rw [wordMap_append]
    refine wordMap_mono e ?_
    rw [wordMap_cons_eq]
    cases d <;> norm_num [wordMap]
  change wordMap (e ++ [d]) 0 - cellPad (e ++ [d]).length ≤ t ∧
    t ≤ wordMap (e ++ [d]) 1 + cellPad (e ++ [d]).length at ht
  rw [hlen] at ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

-- Exact first interior cells; these are not cells [false] and [true].
theorem first_left : cellN [false, true] = Icc (19 / 90 : ℝ) (31 / 90) := by
  norm_num [cellN, cellPad, wordMap]
theorem first_right : cellN [true, false] = Icc (59 / 90 : ℝ) (71 / 90) := by
  norm_num [cellN, cellPad, wordMap]

-- All left-branch cells have the stated explicit scale.
theorem left_word (k : ℕ) (x : ℝ) :
    wordMap (List.replicate k false ++ [true]) x = (2 + x) * (1 / 3 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => simp [wordMap]; ring
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, wordMap_cons_eq, Bool.false_eq_true,
      ite_false]
    rw [ih, pow_succ]
    ring
#print axioms Review.cell_child_strict
end Review
