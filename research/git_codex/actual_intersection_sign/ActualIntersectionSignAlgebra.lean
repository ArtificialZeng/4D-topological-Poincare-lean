import ActualIntersectionSignTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Poincare4D.ActualIntersectionSign

/-- Explicit diagonal action of the two independent source basis changes. -/
def sourceChange (P Q : SourceMatrix) : AmbientMatrix :=
  !![P 0 0, P 0 1, 0, 0;
     P 1 0, P 1 1, 0, 0;
     0, 0, Q 0 0, Q 0 1;
     0, 0, Q 1 0, Q 1 1]

theorem jointMatrix_ambient_mul (A B : SheetMatrix) (C : AmbientMatrix) :
    jointMatrix (C * A) (C * B) = C * jointMatrix A B := by
  ext i j
  fin_cases j <;> simp [jointMatrix, Matrix.mul_apply]

theorem jointMatrix_source_mul (A B : SheetMatrix) (P Q : SourceMatrix) :
    jointMatrix (A * P) (B * Q) = jointMatrix A B * sourceChange P Q := by
  ext i j
  fin_cases j <;> simp [jointMatrix, sourceChange, Matrix.mul_apply, Fin.sum_univ_succ]

theorem sourceChange_det (P Q : SourceMatrix) :
    (sourceChange P Q).det = P.det * Q.det := by
  rw [Matrix.det_fin_two P, Matrix.det_fin_two Q]
  simp [sourceChange, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem jointMatrix_source_det (A B : SheetMatrix) (P Q : SourceMatrix) :
    (jointMatrix (A * P) (B * Q)).det = (jointMatrix A B).det * (P.det * Q.det) := by
  rw [jointMatrix_source_mul, Matrix.det_mul, sourceChange_det]

theorem localSign_eq_one_or_neg_one (A B : SheetMatrix)
    (h : (jointMatrix A B).det ≠ 0) : localSign A B = 1 ∨ localSign A B = -1 := by
  rcases h.lt_or_gt with hneg | hpos
  · right
    simp [localSign, sign_neg hneg]
  · left
    simp [localSign, sign_pos hpos]

theorem localSign_ambient_pos (A B : SheetMatrix) (C : AmbientMatrix) (hC : 0 < C.det) :
    localSign (C * A) (C * B) = localSign A B := by
  simp [localSign, jointMatrix_ambient_mul, Matrix.det_mul, sign_mul, sign_pos hC]

theorem localSign_sources_pos (A B : SheetMatrix) (P Q : SourceMatrix)
    (hP : 0 < P.det) (hQ : 0 < Q.det) :
    localSign (A * P) (B * Q) = localSign A B := by
  simp [localSign, jointMatrix_source_det, sign_mul, sign_pos hP, sign_pos hQ]

theorem localSign_first_reversing (A B : SheetMatrix) (P Q : SourceMatrix)
    (hP : P.det < 0) (hQ : 0 < Q.det) :
    localSign (A * P) (B * Q) = -localSign A B := by
  simp [localSign, jointMatrix_source_det, sign_mul, sign_neg hP, sign_pos hQ]

theorem localSign_second_reversing (A B : SheetMatrix) (P Q : SourceMatrix)
    (hP : 0 < P.det) (hQ : Q.det < 0) :
    localSign (A * P) (B * Q) = -localSign A B := by
  simp [localSign, jointMatrix_source_det, sign_mul, sign_pos hP, sign_neg hQ]

/-- Swapping two blocks of two columns is two transpositions, hence even. -/
def blockSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

theorem jointMatrix_swap (A B : SheetMatrix) :
    jointMatrix B A = (jointMatrix A B).submatrix id blockSwap := by
  ext i j
  fin_cases j <;> norm_num [jointMatrix, Matrix.submatrix_apply, blockSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_def]

theorem jointMatrix_swap_det (A B : SheetMatrix) :
    (jointMatrix B A).det = (jointMatrix A B).det := by
  rw [jointMatrix_swap, Matrix.det_permute']
  norm_num [blockSwap, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap]

theorem localSign_swap (A B : SheetMatrix) : localSign B A = localSign A B := by
  simp only [localSign, jointMatrix_swap_det]

/-- Negating a whole oriented two-plane has determinant (-1)^2 = 1. -/
theorem jointMatrix_neg_second_det (A B : SheetMatrix) :
    (jointMatrix A (-B)).det = (jointMatrix A B).det := by
  have h := jointMatrix_source_det A B (1 : SourceMatrix) (-1 : SourceMatrix)
  simpa [Matrix.det_neg] using h

theorem localSign_neg_second (A B : SheetMatrix) : localSign A (-B) = localSign A B := by
  simp only [localSign, jointMatrix_neg_second_det]

theorem localSignAlgebraTarget_holds : localSignAlgebraTarget :=
  ⟨localSign_eq_one_or_neg_one, localSign_ambient_pos, localSign_sources_pos,
    localSign_first_reversing, localSign_second_reversing, localSign_swap,
    jointMatrix_neg_second_det⟩

end Poincare4D.ActualIntersectionSign
