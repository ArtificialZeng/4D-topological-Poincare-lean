import NativeChartMixedNonsingularTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeChartMixedNonsingular
open Set Function Filter Metric Topology
open scoped Classical
open ActualNativeChartMixedCoefficient ActualIntersectionSign

/-- The actual ordered real coordinates (Re1,Im1,Re2,Im2), with explicit inverse. -/
def complexPairLinearEquiv : (ℂ × ℂ) ≃ₗ[ℝ] R4 where
  toFun := complexPairCoordinates
  invFun q := ((q 0:ℂ)+(q 1:ℂ)*Complex.I,(q 2:ℂ)+(q 3:ℂ)*Complex.I)
  left_inv z := by
    apply Prod.ext <;> apply Complex.ext <;> simp [complexPairCoordinates]
  right_inv q := by
    funext i
    fin_cases i <;> simp [complexPairCoordinates]
  map_add' z w := by
    funext i
    fin_cases i <;> simp [complexPairCoordinates]
  map_smul' a z := by
    funext i
    fin_cases i <;> simp [complexPairCoordinates]

def complexPairContinuousEquiv : (ℂ × ℂ) ≃L[ℝ] R4 :=
  complexPairLinearEquiv.toContinuousLinearEquiv

/-- Coordinate conjugation of the ACTUAL difference, not an assumed matrix. -/
def coordinateDifference (A B : ℂ →L[ℝ] (ℂ × ℂ)) : R4 →L[ℝ] R4 :=
  complexPairContinuousEquiv.toContinuousLinearMap.comp
    ((A.coprod (-B)).comp complexPairContinuousEquiv.symm.toContinuousLinearMap)

theorem coordinateDifference_matrix (A B : ℂ →L[ℝ] (ℂ × ℂ)) :
    derivativeMatrix (coordinateDifference A B)=
      jointMatrix (complexSheetMatrix A) (-complexSheetMatrix B) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [derivativeMatrix,LinearMap.toMatrix'_apply,coordinateDifference,
      complexPairContinuousEquiv,complexPairLinearEquiv,complexSheetMatrix,
      complexPairCoordinates,jointMatrix]

/-- Actual surjectivity gives a nonzero determinant. The two negative second
columns are handled by the existing EVEN two-plane sign algebra. -/
theorem complex_jointMatrix_det_ne_zero (A B : ℂ →L[ℝ] (ℂ × ℂ))
    (hs : Surjective (A.coprod (-B))) :
    (jointMatrix (complexSheetMatrix A) (complexSheetMatrix B)).det ≠ 0 := by
  have hsD : Surjective (coordinateDifference A B) :=
    complexPairContinuousEquiv.surjective.comp
      (hs.comp complexPairContinuousEquiv.symm.surjective)
  have hi : Injective (coordinateDifference A B) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsD
  have hInv : (coordinateDifference A B).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hsD),rfl⟩
  have hn := derivativeMatrix_det_ne_zero (coordinateDifference A B) hInv
  rw [coordinateDifference_matrix,jointMatrix_neg_second_det] at hn
  exact hn

end Poincare4D.ActualNativeChartMixedNonsingular
#print axioms Poincare4D.ActualNativeChartMixedNonsingular.complexPairLinearEquiv
#print axioms Poincare4D.ActualNativeChartMixedNonsingular.coordinateDifference_matrix
#print axioms Poincare4D.ActualNativeChartMixedNonsingular.complex_jointMatrix_det_ne_zero
