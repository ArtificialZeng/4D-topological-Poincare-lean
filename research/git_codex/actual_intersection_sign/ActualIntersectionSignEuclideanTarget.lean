import ActualIntersectionSignDerivative
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIntersectionSign

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev euclideanCoordinates2 : E2 ≃L[ℝ] R2 := EuclideanSpace.equiv (Fin 2) ℝ
abbrev euclideanCoordinates4 : E4 ≃L[ℝ] R4 := EuclideanSpace.equiv (Fin 4) ℝ

/-- Standard ordered coordinates of a genuine Euclidean sheet. -/
def coordinateSheet (f : E2 → E4) : R2 → R4 :=
  fun u => euclideanCoordinates4 (f (euclideanCoordinates2.symm u))

def coordinateDerivative (A : E2 →L[ℝ] E4) : R2 →L[ℝ] R4 :=
  (euclideanCoordinates4 : E4 →L[ℝ] R4).comp
    (A.comp (euclideanCoordinates2.symm : R2 →L[ℝ] E2))

/-- Direct E2/E4 consumer. Invertibility is the actual product difference
of the two Euclidean sheet derivatives, not an assumed matrix sign. -/
def euclideanSheetDifferenceTarget : Prop :=
  ∀ (f g : E2 → E4) (A B : E2 →L[ℝ] E4) (u v : E2),
    HasFDerivAt f A u → HasFDerivAt g B v →
    (A.coprod (-B)).IsInvertible →
    let Ac := sheetDerivativeMatrix (coordinateDerivative A)
    let Bc := sheetDerivativeMatrix (coordinateDerivative B)
    let z := Fin.append (euclideanCoordinates2 u) (euclideanCoordinates2 v)
    HasFDerivAt (sheetDifference (coordinateSheet f) (coordinateSheet g))
      (differenceDerivative (coordinateDerivative A) (coordinateDerivative B)) z ∧
    derivativeMatrix (fderiv ℝ
      (sheetDifference (coordinateSheet f) (coordinateSheet g)) z) = jointMatrix Ac (-Bc) ∧
    (jointMatrix Ac Bc).det ≠ 0 ∧
    ((SignType.sign (derivativeMatrix (fderiv ℝ
      (sheetDifference (coordinateSheet f) (coordinateSheet g)) z)).det : SignType) : ℤ) =
        localSign Ac Bc ∧
    (localSign Ac Bc = 1 ∨ localSign Ac Bc = -1)

end Poincare4D.ActualIntersectionSign
