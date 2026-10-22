import EndpointIntersectionTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Classical
namespace Poincare4D.ActualEndpointIntersectionCoefficients
open ActualIntersectionSign
open ActualEndpointWhitneyDeterminants

/-- The actual source sum has the original literal joint matrix. -/
theorem jointCoordinates_matrix (L R : E2 →L[ℝ] E4) :
    derivativeMatrix (jointCoordinates L R) = jointMatrix (sheetMatrix L) (sheetMatrix R) := by
  ext i j
  fin_cases j <;> simp [derivativeMatrix,LinearMap.toMatrix'_apply,jointCoordinates,
    sheetMatrix,sheetDerivativeMatrix,jointMatrix]

/-- The 2+2 off-diagonal block matrix has POSITIVE block-swap parity. -/
def offDiagonal (A B : SourceMatrix) : AmbientMatrix :=
  !![0,0,A 0 0,A 0 1;
     0,0,A 1 0,A 1 1;
     B 0 0,B 0 1,0,0;
     B 1 0,B 1 1,0,0]

theorem offDiagonal_det (A B : SourceMatrix) : (offDiagonal A B).det = A.det*B.det := by
  rw [Matrix.det_fin_two A,Matrix.det_fin_two B]
  simp [offDiagonal,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove]
  ring

/-- Applying the ACTUAL normals to the ACTUAL joint derivative gives the
literal anti-diagonal blocks. The zero blocks follow from annihilation. -/
theorem paired_joint_matrix (L R : E2 →L[ℝ] E4) (NT NS : E4 →L[ℝ] E2)
    (hTL : ∀ v, NT (L v)=0) (hSR : ∀ v, NS (R v)=0) :
    derivativeMatrix ((pairedCoordinates NT NS).comp (jointCoordinates L R)) =
      offDiagonal (readingMatrix NT R) (readingMatrix NS L) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [derivativeMatrix,LinearMap.toMatrix'_apply,pairedCoordinates,jointCoordinates,
      readingMatrix,offDiagonal,coordinateDerivative,splitEuclideanEquiv,splitLinearEquiv,
      ContinuousLinearEquiv.prodCongr_apply,Fin.append,Fin.addCases,hTL,hSR]

/-- Nonzero determinant from genuine injectivity of a finite coordinate map. -/
theorem coordinate_det_ne_zero {n : ℕ} (D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hi : Injective D) : D.toMatrix'.det ≠ 0 := by
  let e := LinearEquiv.ofInjectiveEndo D hi
  have he : e.symm.toLinearMap.comp D = LinearMap.id := by
    apply LinearMap.ext
    exact e.symm_apply_apply
  have hm := congrArg (fun F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) => F.toMatrix') he
  have hh : e.symm.toLinearMap.toMatrix' * D.toMatrix' = 1 := by
    simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id] using hm
  exact (Matrix.isUnit_det_of_left_inverse hh).ne_zero

theorem readingMatrix_det_ne_zero (N : E4 →L[ℝ] E2) (L : E2 →L[ℝ] E4)
    (hi : Injective (N.comp L)) : (readingMatrix N L).det ≠ 0 := by
  apply coordinate_det_ne_zero
  exact euclideanCoordinates2.injective.comp (hi.comp euclideanCoordinates2.symm.injective)

theorem pairedCoordinates_det_ne_zero (NT NS : E4 →L[ℝ] E2)
    (hi : Injective (NT.prod NS)) : (derivativeMatrix (pairedCoordinates NT NS)).det ≠ 0 := by
  apply coordinate_det_ne_zero
  exact splitEuclideanEquiv.symm.injective.comp (hi.comp euclideanCoordinates4.symm.injective)

/-- Multiplication of computed signs follows the actual real identity. -/
theorem integerSign_mul (x y : ℝ) : integerSign (x*y) = integerSign x * integerSign y := by
  simp [integerSign,sign_mul]

theorem normalIntersectionFactorizationTarget_holds : normalIntersectionFactorizationTarget := by
  intro L R NT NS hL hR hpair hTL hSR
  have hm := paired_joint_matrix L R NT NS hTL hSR
  have hdet : (derivativeMatrix ((pairedCoordinates NT NS).comp (jointCoordinates L R))).det =
      (readingMatrix NT R).det * (readingMatrix NS L).det := by rw [hm,offDiagonal_det]
  have hcomp : derivativeMatrix ((pairedCoordinates NT NS).comp (jointCoordinates L R)) =
      derivativeMatrix (pairedCoordinates NT NS) * derivativeMatrix (jointCoordinates L R) :=
    LinearMap.toMatrix'_comp _ _
  have hprod : (derivativeMatrix (pairedCoordinates NT NS)).det * (jointMatrix (sheetMatrix L) (sheetMatrix R)).det =
      (readingMatrix NT R).det * (readingMatrix NS L).det := by
    rw [hcomp,Matrix.det_mul,jointCoordinates_matrix] at hdet
    exact hdet
  have hNS : Injective (NS.comp L) := second_reading_injective_of_pair L NT NS hL hpair hTL
  have hNT : Injective (NT.comp R) := by
    intro v w he
    apply hR
    apply hpair
    exact Prod.ext he ((hSR v).trans (hSR w).symm)
  have hnR := readingMatrix_det_ne_zero NT R hNT
  have hnL := readingMatrix_det_ne_zero NS L hNS
  have hnJ : (jointMatrix (sheetMatrix L) (sheetMatrix R)).det ≠ 0 := by
    intro hz
    have hh := hprod
    rw [hz,mul_zero] at hh
    exact (mul_ne_zero hnR hnL) hh.symm
  refine ⟨hdet,hprod,pairedCoordinates_det_ne_zero NT NS hpair,hnR,hnL,hnJ,?_⟩
  have hh := congrArg integerSign hprod
  rw [integerSign_mul,integerSign_mul] at hh
  change integerSign (jointMatrix (sheetMatrix L) (sheetMatrix R)).det * _ = _
  rw [mul_comm]
  exact hh

end Poincare4D.ActualEndpointIntersectionCoefficients
#print axioms Poincare4D.ActualEndpointIntersectionCoefficients.normalIntersectionFactorizationTarget_holds
