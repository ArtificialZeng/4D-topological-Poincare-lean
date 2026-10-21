import ActualIntersectionSignAlgebra

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Poincare4D.ActualIntersectionSign

@[simp] theorem splitLeft_append (u v : R2) : splitLeft (Fin.append u v) = u := by
  ext j
  simp [splitLeft]

@[simp] theorem splitRight_append (u v : R2) : splitRight (Fin.append u v) = v := by
  ext j
  fin_cases j <;> simp [splitRight, Fin.append, Fin.addCases]

/-- The true chain/subtraction rule for the two parameterized local sheets. -/
theorem sheetDifference_hasFDerivAt (f g : R2 → R4) (A B : R2 →L[ℝ] R4) (u v : R2)
    (hf : HasFDerivAt f A u) (hg : HasFDerivAt g B v) :
    HasFDerivAt (sheetDifference f g) (differenceDerivative A B) (Fin.append u v) := by
  have hf' : HasFDerivAt f A (splitLeft (Fin.append u v)) := by simpa using hf
  have hg' : HasFDerivAt g B (splitRight (Fin.append u v)) := by simpa using hg
  exact (hf'.comp _ splitLeft.hasFDerivAt).sub (hg'.comp _ splitRight.hasFDerivAt)

/-- The same true formula for strict derivatives, for use in the local IFT. -/
theorem sheetDifference_hasStrictFDerivAt
    (f g : R2 → R4) (A B : R2 →L[ℝ] R4) (u v : R2)
    (hf : HasStrictFDerivAt f A u) (hg : HasStrictFDerivAt g B v) :
    HasStrictFDerivAt (sheetDifference f g) (differenceDerivative A B) (Fin.append u v) := by
  have hf' : HasStrictFDerivAt f A (splitLeft (Fin.append u v)) := by simpa using hf
  have hg' : HasStrictFDerivAt g B (splitRight (Fin.append u v)) := by simpa using hg
  exact (hf'.comp _ splitLeft.hasStrictFDerivAt).sub (hg'.comp _ splitRight.hasStrictFDerivAt)

@[simp] theorem splitLeft_basis0 :
    splitLeft (Pi.single (0 : Fin 4) 1) = (Pi.single (0 : Fin 2) 1 : R2) := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem splitLeft_basis1 :
    splitLeft (Pi.single (1 : Fin 4) 1) = (Pi.single (1 : Fin 2) 1 : R2) := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem splitLeft_basis2 :
    splitLeft (Pi.single (2 : Fin 4) 1) = (0 : R2) := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem splitLeft_basis3 :
    splitLeft (Pi.single (3 : Fin 4) 1) = (0 : R2) := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem splitRight_basis0 :
    splitRight (Pi.single (0 : Fin 4) 1) = (0 : R2) := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem splitRight_basis1 :
    splitRight (Pi.single (1 : Fin 4) 1) = (0 : R2) := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem splitRight_basis2 :
    splitRight (Pi.single (2 : Fin 4) 1) = (Pi.single (0 : Fin 2) 1 : R2) := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem splitRight_basis3 :
    splitRight (Pi.single (3 : Fin 4) 1) = (Pi.single (1 : Fin 2) 1 : R2) := by
  ext i
  fin_cases i <;> rfl

/-- The derivative's columns are the actual first sheet derivatives followed
by the NEGATIVES of the second sheet derivatives. -/
theorem differenceDerivative_matrix (A B : R2 →L[ℝ] R4) :
    derivativeMatrix (differenceDerivative A B) =
      jointMatrix (sheetDerivativeMatrix A) (-sheetDerivativeMatrix B) := by
  ext i j
  fin_cases j <;>
    simp [derivativeMatrix, LinearMap.toMatrix'_apply, differenceDerivative,
      sheetDerivativeMatrix, jointMatrix]

/-- Invertibility of the actual coordinate derivative supplies a nonzero
real determinant. No determinant or sign certificate is assumed. -/
theorem derivativeMatrix_det_ne_zero (D : R4 →L[ℝ] R4) (hD : D.IsInvertible) :
    (derivativeMatrix D).det ≠ 0 := by
  obtain ⟨e, he⟩ := hD
  have hinv : e.symm.toLinearMap.comp D.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change e.symm (D x) = x
    rw [← he]
    exact e.symm_apply_apply x
  have hm := congrArg (fun L : R4 →ₗ[ℝ] R4 => L.toMatrix') hinv
  have hm' : e.symm.toLinearMap.toMatrix' * derivativeMatrix D = 1 := by
    simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, derivativeMatrix] using hm
  exact (Matrix.isUnit_det_of_left_inverse hm').ne_zero

/-- A real local transverse sheet-difference derivative determines a genuine
`±1` intersection sign, and the two dimension-two negatives do not change it. -/
theorem localSheetDifferenceTarget_holds : localSheetDifferenceTarget := by
  intro f g A B u v hf hg
  have hd := sheetDifference_hasFDerivAt f g A B u v hf hg
  have hm : derivativeMatrix (fderiv ℝ (sheetDifference f g) (Fin.append u v)) =
      jointMatrix (sheetDerivativeMatrix A) (-sheetDerivativeMatrix B) := by
    rw [hd.fderiv, differenceDerivative_matrix]
  refine ⟨hd, hm, fun hD => ?_⟩
  have hdet : (jointMatrix (sheetDerivativeMatrix A) (sheetDerivativeMatrix B)).det ≠ 0 := by
    have hn := derivativeMatrix_det_ne_zero _ hD
    rwa [differenceDerivative_matrix, jointMatrix_neg_second_det] at hn
  refine ⟨hdet, ?_, localSign_eq_one_or_neg_one _ _ hdet⟩
  rw [hm, jointMatrix_neg_second_det]
  rfl

end Poincare4D.ActualIntersectionSign
