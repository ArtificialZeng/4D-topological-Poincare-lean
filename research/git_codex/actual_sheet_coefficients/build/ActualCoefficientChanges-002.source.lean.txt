import ActualCoefficientChangeTarget
import ActualSheetCoefficients

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualSheetCoefficients
open CleanSphereArcs ActualIntersectionSign
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- All conversions use the fixed Euclidean/Pi continuous linear equivalences. -/
theorem coordinateDerivative_comp (A : E2 →L[ℝ] E4)
    (C : E4 →L[ℝ] E4) (P : E2 →L[ℝ] E2) :
    coordinateDerivative (C.comp (A.comp P)) =
      (ambientCoordinateDerivative C).comp
        ((coordinateDerivative A).comp (sourceCoordinateDerivative P)) := by
  apply ContinuousLinearMap.ext
  intro x
  simp [coordinateDerivative, ambientCoordinateDerivative, sourceCoordinateDerivative]

theorem sheetDerivativeMatrix_eq_toMatrix (A : R2 →L[ℝ] R4) :
    sheetDerivativeMatrix A=A.toLinearMap.toMatrix' := rfl

/-- The matrix of the ACTUAL chain-rule derivative, in the fixed coordinates. -/
theorem sheetMatrix_chain (A : E2 →L[ℝ] E4)
    (C : E4 →L[ℝ] E4) (P : E2 →L[ℝ] E2) :
    sheetDerivativeMatrix (coordinateDerivative (C.comp (A.comp P))) =
      ambientJacobianMatrix C * sheetDerivativeMatrix (coordinateDerivative A) *
        sourceJacobianMatrix P := by
  rw [coordinateDerivative_comp]
  change LinearMap.toMatrix' ((ambientCoordinateDerivative C).toLinearMap.comp
      ((coordinateDerivative A).toLinearMap.comp (sourceCoordinateDerivative P).toLinearMap)) =
    (ambientCoordinateDerivative C).toLinearMap.toMatrix' *
      (coordinateDerivative A).toLinearMap.toMatrix' *
      (sourceCoordinateDerivative P).toLinearMap.toMatrix'
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, Matrix.mul_assoc]

/-- Only root's determinant laws are used; positivity is an explicit input. -/
theorem meeting_coefficient_positive_changes (A B : E2 →L[ℝ] E4)
    (C : E4 →L[ℝ] E4) (P Q : E2 →L[ℝ] E2)
    (hP : 0 < (sourceJacobianMatrix P).det)
    (hQ : 0 < (sourceJacobianMatrix Q).det)
    (hC : 0 < (ambientJacobianMatrix C).det) :
    localSign (sheetDerivativeMatrix (coordinateDerivative (C.comp (A.comp P))))
      (sheetDerivativeMatrix (coordinateDerivative (C.comp (B.comp Q)))) =
      localSign (sheetDerivativeMatrix (coordinateDerivative A))
        (sheetDerivativeMatrix (coordinateDerivative B)) := by
  rw [sheetMatrix_chain, sheetMatrix_chain, Matrix.mul_assoc, Matrix.mul_assoc,
    localSign_ambient_pos _ _ _ hC, localSign_sources_pos _ _ _ _ hP hQ]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [IsManifold (𝓡∂ 4) ∞ X]

theorem actualCoordinateChangeTarget_holds : actualCoordinateChangeTarget := by
  intro X _ _ _ _ f g hfs hgs a b h s t c u v hs ht hsu htv hc hP hQ hC
  have hF := originalSheetGerm_hasFDerivAt f hfs a
  have hG : HasFDerivAt (originalSheetGerm g b)
      (secondSheetDerivative f g a b h) (sourceCoordinate b) := by
    rw [secondSheetDerivative_eq_first]
    exact originalSheetGerm_hasFDerivAt g hgs b
  have hmeet := originalSheetGerm_meeting f g a b h
  have hPder := (hs.differentiableAt (by simp)).hasFDerivAt
  have hQder := (ht.differentiableAt (by simp)).hasFDerivAt
  have hCder := (hc.differentiableAt (by simp)).hasFDerivAt
  have hFu : HasFDerivAt (originalSheetGerm f a) (firstSheetDerivative f a) (s u) := by
    simpa only [hsu] using hF
  have hGv : HasFDerivAt (originalSheetGerm g b)
      (secondSheetDerivative f g a b h) (t v) := by
    simpa only [htv] using hG
  have hCF : HasFDerivAt c
      (fderiv ℝ c (originalSheetGerm f a (sourceCoordinate a)))
      ((originalSheetGerm f a ∘ s) u) := by
    simpa only [Function.comp_apply, hsu] using hCder
  have hCG : HasFDerivAt c
      (fderiv ℝ c (originalSheetGerm f a (sourceCoordinate a)))
      ((originalSheetGerm g b ∘ t) v) := by
    simpa only [Function.comp_apply, htv, ← hmeet] using hCder
  have hleft := (hCF.comp u (hFu.comp u hPder)).fderiv
  have hright := (hCG.comp v (hGv.comp v hQder)).fderiv
  refine ⟨⟨hleft,hright⟩,?_⟩
  dsimp [euclideanMapCoefficient]
  rw [hleft,hright]
  exact meeting_coefficient_positive_changes _ _ _ _ _ hP hQ hC

end Poincare4D.ActualSheetCoefficients

#print axioms Poincare4D.ActualSheetCoefficients.actualCoordinateChangeTarget_holds
