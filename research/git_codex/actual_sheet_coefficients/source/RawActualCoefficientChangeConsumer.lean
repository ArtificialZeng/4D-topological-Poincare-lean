import ActualCoefficientChanges

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualSheetCoefficients
open CleanSphereArcs ActualIntersectionSign
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩


/-- Expanded original-germ consumer of the frozen coordinate-change contract. -/
theorem actualCoordinateChangeConsumer :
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
      (c ∘ originalSheetGerm g b ∘ t) u v=meetingCoefficient f g a b h := actualCoordinateChangeTarget_holds

end Poincare4D.ActualSheetCoefficients

#print axioms Poincare4D.ActualSheetCoefficients.actualCoordinateChangeConsumer
