import ActualSheetCoefficientTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualSheetCoefficients
open CleanSphereArcs ActualIntersectionSign
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

def sourceCoordinateDerivative (P : E2 →L[ℝ] E2) : R2 →L[ℝ] R2 :=
  (euclideanCoordinates2 : E2 →L[ℝ] R2).comp
    (P.comp (euclideanCoordinates2.symm : R2 →L[ℝ] E2))
def ambientCoordinateDerivative (C : E4 →L[ℝ] E4) : R4 →L[ℝ] R4 :=
  (euclideanCoordinates4 : E4 →L[ℝ] R4).comp
    (C.comp (euclideanCoordinates4.symm : R4 →L[ℝ] E4))
def sourceJacobianMatrix (P : E2 →L[ℝ] E2) : SourceMatrix :=
  (sourceCoordinateDerivative P).toLinearMap.toMatrix'
def ambientJacobianMatrix (C : E4 →L[ℝ] E4) : AmbientMatrix :=
  derivativeMatrix (ambientCoordinateDerivative C)
def euclideanMapCoefficient (F G : E2 → E4) (u v : E2) : ℤ :=
  localSign (sheetDerivativeMatrix (coordinateDerivative (fderiv ℝ F u)))
    (sheetDerivativeMatrix (coordinateDerivative (fderiv ℝ G v)))

/-- Actual smooth coordinate germs, actual point agreements and actual
Jacobian determinants. Positivity is an explicit orientation-compatibility
input; it is never inferred merely from smoothness. -/
def actualCoordinateChangeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] (f g : C(SphereTwo,X)),
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f → ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g →
    ∀ a b (h : f a=g b) (s t : E2 → E2) (c : E4 → E4) (u v : E2),
    ContDiffAt ℝ ∞ s u → ContDiffAt ℝ ∞ t v →
    s u=sourceCoordinate a → t v=sourceCoordinate b →
    ContDiffAt ℝ ∞ c (originalSheetGerm f a (sourceCoordinate a)) →
    0 < (sourceJacobianMatrix (fderiv ℝ s u)).det →
    0 < (sourceJacobianMatrix (fderiv ℝ t v)).det →
    0 < (ambientJacobianMatrix (fderiv ℝ c
      (originalSheetGerm f a (sourceCoordinate a)))).det →
    (let A := firstSheetDerivative f a
     let B := secondSheetDerivative f g a b h
     let C := fderiv ℝ c (originalSheetGerm f a (sourceCoordinate a))
     let P := fderiv ℝ s u
     let Q := fderiv ℝ t v
     fderiv ℝ (c ∘ originalSheetGerm f a ∘ s) u=C.comp (A.comp P) ∧
     fderiv ℝ (c ∘ originalSheetGerm g b ∘ t) v=C.comp (B.comp Q)) ∧
    euclideanMapCoefficient (c ∘ originalSheetGerm f a ∘ s)
      (c ∘ originalSheetGerm g b ∘ t) u v=meetingCoefficient f g a b h

end Poincare4D.ActualSheetCoefficients
