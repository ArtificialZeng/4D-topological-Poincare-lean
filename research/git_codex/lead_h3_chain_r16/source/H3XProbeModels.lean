import H3XSlideGeneration

/-! Small inhabited tests of the arithmetic and height clauses. -/
set_option autoImplicit false
namespace Poincare4D.H3X

open Matrix

def rankTwoMatrix : Matrix (Fin 2) (Fin 2) ℤ := fun i j => if i = 0 then (if j = 0 then 2 else 3) else if j = 0 then 3 else 5

theorem rankTwoMatrix_generated : SlideProduct rankTwoMatrix := by
  apply slide_generation
  have hd : rankTwoMatrix.det = 1 := by
    norm_num [rankTwoMatrix, Matrix.det_fin_two]
  rw [hd]
  exact isUnit_one

def threeHitSign (i : Fin 3) : ℤ := if i = 2 then -1 else 1

theorem two_excess_hits :
    (∑ i : Fin 3, threeHitSign i) = 1 ∧
      threeHitSign 0 = 1 ∧ (1 : Fin 3) ≠ 2 ∧ threeHitSign 1 = -threeHitSign 2 := by
  norm_num [Fin.sum_univ_succ, threeHitSign]

theorem two_excess_do_not_fit_zero_towers :
    IsEmpty ((Fin 0 × Bool) ≃ {i : Fin 3 // i ≠ 0}) := by
  refine ⟨fun e => ?_⟩
  have h : (1 : Fin 3) ≠ 0 := by decide
  exact (e.symm ⟨1, h⟩).1.elim0

theorem one_tower_covers_two_excess :
    Nonempty ((Fin 1 × Bool) ≃ {k : Fin 3 // k ≠ 0}) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  decide

theorem two_height_points_block_global_level :
    ¬ ∃ h : ℤ, ∀ i : Fin 2, (i.val : ℤ) = h := by
  rintro ⟨h, hh⟩
  have he : ((0 : Fin 2).val : ℤ) = ((1 : Fin 2).val : ℤ) := (hh 0).trans (hh 1).symm
  norm_num at he

#print axioms rankTwoMatrix_generated
#print axioms two_excess_hits
#print axioms two_excess_do_not_fit_zero_towers
#print axioms one_tower_covers_two_excess
#print axioms two_height_points_block_global_level
end Poincare4D.H3X
