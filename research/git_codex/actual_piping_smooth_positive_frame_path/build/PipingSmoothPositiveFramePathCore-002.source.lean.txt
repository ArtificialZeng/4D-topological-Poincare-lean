import PipingSmoothPositiveFramePathTarget
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Transvection

noncomputable section
set_option autoImplicit false
open Set Matrix
open scoped ContDiff Matrix.Norms.Elementwise

namespace Poincare4D.ActualPipingSmoothPositiveFramePath

abbrev FrameMatrix := Matrix (Fin 3) (Fin 3) ℝ

private theorem contDiff_matrix_entries (f : ℝ → FrameMatrix)
    (hf : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun t => f t i j)) : ContDiff ℝ ∞ f :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr (hf i)

private theorem contDiff_matrix_mul {f g : ℝ → FrameMatrix}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t => f t * g t) := by
  apply contDiff_matrix_entries
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ =>
    (contDiff_pi.mp (contDiff_pi.mp hf i) k).mul (contDiff_pi.mp (contDiff_pi.mp hg k) j)

private def transvectionPath (l : List (TransvectionStruct (Fin 3) ℝ)) (t : ℝ) : FrameMatrix :=
  (l.map fun v => Matrix.transvection v.i v.j (Real.smoothTransition t * v.c)).prod

private theorem contDiff_transvectionPath (l : List (TransvectionStruct (Fin 3) ℝ)) :
    ContDiff ℝ ∞ (transvectionPath l) := by
  induction l with
  | nil => exact contDiff_const
  | cons v l ih =>
    apply contDiff_matrix_mul (g := transvectionPath l) _ ih
    apply contDiff_matrix_entries
    intro i j
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
    split
    · exact contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
    · exact contDiff_const

private theorem det_transvectionPath (l : List (TransvectionStruct (Fin 3) ℝ)) (t : ℝ) :
    (transvectionPath l t).det = 1 := by
  induction l with
  | nil => simp [transvectionPath]
  | cons v l ih =>
    simpa only [transvectionPath, List.map_cons, List.prod_cons, Matrix.det_mul,
      Matrix.det_transvection_of_ne _ _ v.hij, one_mul] using ih

private theorem transvectionPath_left (l : List (TransvectionStruct (Fin 3) ℝ))
    {t : ℝ} (ht : t ≤ 0) : transvectionPath l t = 1 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Matrix.transvection v.i v.j (Real.smoothTransition t * v.c) * transvectionPath l t = 1
    simp [Real.smoothTransition.zero_of_nonpos ht, ih]

private theorem transvectionPath_right (l : List (TransvectionStruct (Fin 3) ℝ))
    {t : ℝ} (ht : 1 ≤ t) : transvectionPath l t = (l.map TransvectionStruct.toMatrix).prod := by
  simp only [transvectionPath, Real.smoothTransition.one_of_one_le ht, one_mul]
  rfl

/-- The positively oriented rotation with the indicated coordinate axis fixed. -/
private def coordinateRotation (fixed : Fin 3) (a : ℝ) : FrameMatrix :=
  if fixed = 0 then !![1, 0, 0; 0, Real.cos a, -Real.sin a; 0, Real.sin a, Real.cos a]
  else if fixed = 1 then !![Real.cos a, 0, -Real.sin a; 0, 1, 0; Real.sin a, 0, Real.cos a]
  else !![Real.cos a, -Real.sin a, 0; Real.sin a, Real.cos a, 0; 0, 0, 1]

private theorem contDiff_coordinateRotation (fixed : Fin 3) :
    ContDiff ℝ ∞ (coordinateRotation fixed) := by
  apply contDiff_matrix_entries
  intro i j
  fin_cases fixed <;> fin_cases i <;> fin_cases j <;>
    simp [coordinateRotation] <;> fun_prop

private theorem det_coordinateRotation (fixed : Fin 3) (a : ℝ) :
    (coordinateRotation fixed a).det = 1 := by
  fin_cases fixed <;> norm_num [coordinateRotation, Matrix.det_fin_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq a]

private theorem coordinateRotation_zero (fixed : Fin 3) : coordinateRotation fixed 0 = 1 := by
  ext i j
  fin_cases fixed <;> fin_cases i <;> fin_cases j <;>
    norm_num [coordinateRotation, Matrix.one_apply]

private theorem coordinateRotation_pi (fixed : Fin 3) :
    coordinateRotation fixed Real.pi = diagonal (fun i => if i = fixed then 1 else -1) := by
  ext i j
  fin_cases fixed <;> fin_cases i <;> fin_cases j <;>
    norm_num [coordinateRotation, Matrix.diagonal_apply]

private def positiveDiagonalPath (d : Fin 3 → ℝ) (t : ℝ) : FrameMatrix :=
  diagonal fun i => (1 - Real.smoothTransition t) + Real.smoothTransition t * |d i|

private theorem contDiff_positiveDiagonalPath (d : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (positiveDiagonalPath d) := by
  apply contDiff_matrix_entries
  intro i j
  simp only [positiveDiagonalPath, Matrix.diagonal_apply]
  split
  · exact (contDiff_const.sub Real.smoothTransition.contDiff).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  · exact contDiff_const

private theorem det_positiveDiagonalPath (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) (t : ℝ) :
    0 < (positiveDiagonalPath d t).det := by
  rw [positiveDiagonalPath, Matrix.det_diagonal]
  apply Finset.prod_pos
  intro i _
  rcases (Real.smoothTransition.nonneg t).eq_or_lt with he | hp
  · rw [← he]
    norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.smoothTransition.le_one t))
      (mul_pos hp (abs_pos.mpr (hd i)))

private theorem positiveDiagonalPath_left (d : Fin 3 → ℝ) {t : ℝ} (ht : t ≤ 0) :
    positiveDiagonalPath d t = 1 := by
  simp [positiveDiagonalPath, Real.smoothTransition.zero_of_nonpos ht]

private theorem positiveDiagonalPath_right (d : Fin 3 → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    positiveDiagonalPath d t = diagonal (fun i => |d i|) := by
  simp [positiveDiagonalPath, Real.smoothTransition.one_of_one_le ht]

private theorem diagonal_sign_cases {d : Fin 3 → ℝ} (hd : 0 < ∏ i, d i) :
    (∀ i, 0 < d i) ∨ ∃ k : Fin 3, 0 < d k ∧ ∀ i, i ≠ k → d i < 0 := by
  rw [Fin.prod_univ_three] at hd
  rcases mul_pos_iff.mp hd with ⟨h01, h2⟩ | ⟨h01, h2⟩
  · rcases mul_pos_iff.mp h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl (by intro i; fin_cases i <;> assumption)
    · refine Or.inr ⟨2, h2, fun i hi => ?_⟩
      fin_cases i <;> first | assumption | exact False.elim (hi rfl)
  · rcases mul_neg_iff.mp h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine Or.inr ⟨0, h0, fun i hi => ?_⟩
      fin_cases i <;> first | assumption | exact False.elim (hi rfl)
    · refine Or.inr ⟨1, h1, fun i hi => ?_⟩
      fin_cases i <;> first | assumption | exact False.elim (hi rfl)

private theorem exists_diagonal_path (d : Fin 3 → ℝ) (hd : 0 < ∏ i, d i) :
    ∃ H : ℝ → FrameMatrix,
      ContDiff ℝ ∞ H ∧ (∀ t, 0 < (H t).det) ∧
      EqOn H (fun _ => 1) (Iic 0) ∧ EqOn H (fun _ => diagonal d) (Ici 1) := by
  have hdne : ∀ i, d i ≠ 0 := fun i => (Finset.prod_ne_zero_iff.mp hd.ne') i (Finset.mem_univ i)
  rcases diagonal_sign_cases hd with hp | ⟨k, hk, hneg⟩
  · refine ⟨positiveDiagonalPath d, contDiff_positiveDiagonalPath d,
      det_positiveDiagonalPath d hdne, fun _ ht => positiveDiagonalPath_left d ht, fun t ht => ?_⟩
    change 1 ≤ t at ht
    rw [positiveDiagonalPath_right d ht]
    simp only [abs_of_pos (hp _)]
  · let Q : ℝ → FrameMatrix := fun t => coordinateRotation k (Real.pi * Real.smoothTransition t)
    have hQs : ContDiff ℝ ∞ Q :=
      (contDiff_coordinateRotation k).comp (contDiff_const.mul Real.smoothTransition.contDiff)
    refine ⟨fun t => Q t * positiveDiagonalPath d t,
      contDiff_matrix_mul hQs (contDiff_positiveDiagonalPath d), ?_, ?_, ?_⟩
    · intro t
      change 0 < (coordinateRotation k _ * positiveDiagonalPath d t).det
      rw [Matrix.det_mul, det_coordinateRotation, one_mul]
      exact det_positiveDiagonalPath d hdne t
    · intro t ht
      change t ≤ 0 at ht
      change coordinateRotation k _ * positiveDiagonalPath d t = 1
      rw [Real.smoothTransition.zero_of_nonpos ht, mul_zero, coordinateRotation_zero,
        positiveDiagonalPath_left d ht, Matrix.one_mul]
    · intro t ht
      change 1 ≤ t at ht
      change coordinateRotation k _ * positiveDiagonalPath d t = diagonal d
      rw [Real.smoothTransition.one_of_one_le ht, mul_one, coordinateRotation_pi,
        positiveDiagonalPath_right d ht, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i = k
      · subst i
        simp [abs_of_pos hk]
      · simp [hi, abs_of_neg (hneg i hi)]

/-- The actual fixed normal block of a piping transition is reached by a smooth positive path. -/
theorem pipingSmoothPositiveFramePathTarget_holds : pipingSmoothPositiveFramePathTarget := by
  intro B hB
  obtain ⟨l, r, d, hBfactor⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec B
  have hd : 0 < ∏ i, d i := by
    simpa only [hBfactor, Matrix.det_mul, TransvectionStruct.det_toMatrix_prod,
      one_mul, mul_one, Matrix.det_diagonal] using hB
  obtain ⟨D, hDs, hDdet, hDleft, hDright⟩ := exists_diagonal_path d hd
  refine ⟨fun t => transvectionPath l t * D t * transvectionPath r t,
    contDiff_matrix_mul (contDiff_matrix_mul (contDiff_transvectionPath l) hDs)
      (contDiff_transvectionPath r), ?_, ?_, ?_⟩
  · intro t
    rw [Matrix.det_mul, Matrix.det_mul, det_transvectionPath, det_transvectionPath, one_mul, mul_one]
    exact hDdet t
  · intro t ht
    change t ≤ 0 at ht
    simp only [transvectionPath_left l ht, transvectionPath_left r ht, hDleft ht, Matrix.one_mul]
  · intro t ht
    change 1 ≤ t at ht
    change transvectionPath l t * D t * transvectionPath r t = B
    rw [transvectionPath_right l ht, transvectionPath_right r ht, hDright ht, ← hBfactor]

end Poincare4D.ActualPipingSmoothPositiveFramePath

#print axioms Poincare4D.ActualPipingSmoothPositiveFramePath.pipingSmoothPositiveFramePathTarget_holds
