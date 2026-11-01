import NativeMeetingSignTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualWhitneyMeetingEndpointSignComparison
open ActualIntersectionSign ActualSheetCoefficients

def verticalSheetMatrix : SheetMatrix :=
  sheetDerivativeMatrix (coordinateDerivative
    (productFourEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E2 E2)))

theorem verticalSheetMatrix_eq : verticalSheetMatrix=!![0,0;0,0;1,0;0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def upperSheetBlock (A : SheetMatrix) : SourceMatrix :=
  Matrix.of fun i j => A (Fin.castAdd 2 i) j

/-- True ordered block-triangular determinant; no block identity is a raw success input. -/
theorem joint_vertical_det (A : SheetMatrix) :
    (jointMatrix A verticalSheetMatrix).det=(upperSheetBlock A).det := by
  rw [verticalSheetMatrix_eq,Matrix.det_fin_two]
  simp [jointMatrix,upperSheetBlock,Matrix.det_succ_row_zero,Fin.sum_univ_succ,
    Matrix.submatrix_apply,Fin.succAbove]; ring

/-- The actual first normal-coordinate block of an E2/E4 derivative, in fixed ordered coordinates. -/
theorem upper_sheet_coordinate_block (D : E2 →L[ℝ] E4) :
    upperSheetBlock (sheetDerivativeMatrix (coordinateDerivative D))=
      sourceJacobianMatrix ((ContinuousLinearMap.fst ℝ E2 E2).comp
        (productFourEquiv.symm.toContinuousLinearMap.comp D)) := by
  ext i j
  fin_cases i <;> rfl

theorem joint_vertical_coordinate_det (D : E2 →L[ℝ] E4) :
    (jointMatrix (sheetDerivativeMatrix (coordinateDerivative D)) verticalSheetMatrix).det=
      (sourceJacobianMatrix ((ContinuousLinearMap.fst ℝ E2 E2).comp
        (productFourEquiv.symm.toContinuousLinearMap.comp D))).det := by
  rw [joint_vertical_det,upper_sheet_coordinate_block]

theorem source_coordinate_comp (A B : E2 →L[ℝ] E2) :
    sourceCoordinateDerivative (A.comp B)=
      (sourceCoordinateDerivative A).comp (sourceCoordinateDerivative B) := by
  apply ContinuousLinearMap.ext
  intro x
  change euclideanCoordinates2 (A (B (euclideanCoordinates2.symm x)))=
    euclideanCoordinates2 (A (euclideanCoordinates2.symm (euclideanCoordinates2 (B (euclideanCoordinates2.symm x)))))
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem source_matrix_comp (A B : E2 →L[ℝ] E2) :
    sourceJacobianMatrix (A.comp B)=sourceJacobianMatrix A * sourceJacobianMatrix B := by
  unfold sourceJacobianMatrix
  rw [source_coordinate_comp]
  exact LinearMap.toMatrix'_comp _ _

theorem source_matrix_id : sourceJacobianMatrix (ContinuousLinearMap.id ℝ E2)=(1 : SourceMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- A true computed continuous-linear equivalence has a nonzero ordered source determinant. -/
theorem source_equiv_matrix_det_ne_zero (L : E2 ≃L[ℝ] E2) :
    (sourceJacobianMatrix L.toContinuousLinearMap).det≠0 := by
  have h := source_matrix_comp L.symm.toContinuousLinearMap L.toContinuousLinearMap
  have hi : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap=ContinuousLinearMap.id ℝ E2 := by
    apply ContinuousLinearMap.ext
    intro z
    exact L.symm_apply_apply z
  rw [hi,source_matrix_id] at h
  have hd : (sourceJacobianMatrix L.symm.toContinuousLinearMap).det *
      (sourceJacobianMatrix L.toContinuousLinearMap).det=1 := by
    rw [←Matrix.det_mul,←h,Matrix.det_one]
  intro hz
  rw [hz,mul_zero] at hd
  norm_num at hd

/-- The ambient coordinate matrix is that of the genuine conjugated equivalence. -/
theorem ambient_equiv_matrix_det_ne_zero (L : E4 ≃L[ℝ] E4) :
    (ambientJacobianMatrix L.toContinuousLinearMap).det≠0 := by
  unfold ambientJacobianMatrix
  apply derivativeMatrix_det_ne_zero
  let C := euclideanCoordinates4.symm.trans (L.trans euclideanCoordinates4)
  change C.toContinuousLinearMap.IsInvertible
  exact ContinuousLinearMap.isInvertible_equiv (f:=C)

/-- Matrix-level core of the real K/C/J/P comparison. The final actual consumer must
produce its true transformed second-sheet identity from the original tube derivative. -/
theorem top_block_det_after_true_vertical (A B : E2 →L[ℝ] E4)
    (C : E4 →L[ℝ] E4) (P : E2 →L[ℝ] E2)
    (hB : C.comp B=productFourEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E2 E2)) :
    (sourceJacobianMatrix ((ContinuousLinearMap.fst ℝ E2 E2).comp
      (productFourEquiv.symm.toContinuousLinearMap.comp (C.comp (A.comp P))))).det=
      (ambientJacobianMatrix C).det *
        (jointMatrix (sheetDerivativeMatrix (coordinateDerivative A))
          (sheetDerivativeMatrix (coordinateDerivative B))).det * (sourceJacobianMatrix P).det := by
  rw [←joint_vertical_coordinate_det]
  have hb : sheetDerivativeMatrix (coordinateDerivative (C.comp B))=verticalSheetMatrix := by
    rw [hB]
    rfl
  rw [←hb,sheetMatrix_chain A C P]
  have hb0 := sheetMatrix_chain B C (ContinuousLinearMap.id ℝ E2)
  have hid : sourceJacobianMatrix (ContinuousLinearMap.id ℝ E2)=(1 : SourceMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [ContinuousLinearMap.comp_id,hid,Matrix.mul_one] at hb0
  rw [hb0]
  have hd := jointMatrix_source_det
    (ambientJacobianMatrix C * sheetDerivativeMatrix (coordinateDerivative A))
    (ambientJacobianMatrix C * sheetDerivativeMatrix (coordinateDerivative B))
    (sourceJacobianMatrix P) (1 : SourceMatrix)
  simp only [Matrix.mul_one,Matrix.det_one,mul_one] at hd
  rw [jointMatrix_ambient_mul,Matrix.det_mul] at hd
  exact hd

end Poincare4D.ActualWhitneyMeetingEndpointSignComparison
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.top_block_det_after_true_vertical
