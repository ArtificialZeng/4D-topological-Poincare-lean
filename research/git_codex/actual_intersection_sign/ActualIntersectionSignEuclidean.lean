import ActualIntersectionSignEuclideanTarget
import Mathlib.Topology.Algebra.Module.Equiv.Prod

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Poincare4D.ActualIntersectionSign

/-- The actual canonical split of ordered four coordinates into two pairs. -/
def splitLinearEquiv : R4 ≃ₗ[ℝ] R2 × R2 where
  toFun z := (splitLeft z, splitRight z)
  invFun z := Fin.append z.1 z.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    ext i
    fin_cases i <;> rfl
  right_inv z := Prod.ext (splitLeft_append _ _) (splitRight_append _ _)

def splitEuclideanEquiv : R4 ≃L[ℝ] E2 × E2 :=
  splitLinearEquiv.toContinuousLinearEquiv.trans
    (euclideanCoordinates2.symm.prodCongr euclideanCoordinates2.symm)

theorem coordinateSheet_hasFDerivAt
    (f : E2 → E4) (A : E2 →L[ℝ] E4) (u : E2) (hf : HasFDerivAt f A u) :
    HasFDerivAt (coordinateSheet f) (coordinateDerivative A) (euclideanCoordinates2 u) := by
  have hfc : HasFDerivAt f A (euclideanCoordinates2.symm (euclideanCoordinates2 u)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hf
  exact ((euclideanCoordinates4 : E4 →L[ℝ] R4).hasFDerivAt.comp _ hfc).comp _
    (euclideanCoordinates2.symm : R2 →L[ℝ] E2).hasFDerivAt

/-- The coordinate difference derivative is a conjugated version of the
actual Euclidean product difference derivative. -/
theorem coordinate_differenceDerivative (A B : E2 →L[ℝ] E4) :
    differenceDerivative (coordinateDerivative A) (coordinateDerivative B) =
      (euclideanCoordinates4 : E4 →L[ℝ] R4).comp
        ((A.coprod (-B)).comp (splitEuclideanEquiv : R4 →L[ℝ] E2 × E2)) := by
  apply ContinuousLinearMap.ext
  intro x
  simp [differenceDerivative, coordinateDerivative, splitEuclideanEquiv,
    splitLinearEquiv, ContinuousLinearEquiv.prodCongr_apply, sub_eq_add_neg]
  rfl

/-- Genuine Euclidean transversality supplies the invertibility used by the
coordinate sign theorem. Norm/basis conversion is proved, not postulated. -/
theorem coordinate_differenceDerivative_isInvertible (A B : E2 →L[ℝ] E4)
    (h : (A.coprod (-B)).IsInvertible) :
    (differenceDerivative (coordinateDerivative A) (coordinateDerivative B)).IsInvertible := by
  rw [coordinate_differenceDerivative]
  exact ContinuousLinearMap.IsInvertible.comp
    (ContinuousLinearMap.isInvertible_equiv (f := euclideanCoordinates4))
    (h.comp (ContinuousLinearMap.isInvertible_equiv (f := splitEuclideanEquiv)))

theorem euclideanSheetDifferenceTarget_holds : euclideanSheetDifferenceTarget := by
  intro f g A B u v hf hg hD
  have hc := localSheetDifferenceTarget_holds (coordinateSheet f) (coordinateSheet g)
    (coordinateDerivative A) (coordinateDerivative B)
    (euclideanCoordinates2 u) (euclideanCoordinates2 v)
    (coordinateSheet_hasFDerivAt f A u hf) (coordinateSheet_hasFDerivAt g B v hg)
  exact ⟨hc.1, hc.2.1, hc.2.2 (coordinate_differenceDerivative_isInvertible A B hD)⟩

end Poincare4D.ActualIntersectionSign
