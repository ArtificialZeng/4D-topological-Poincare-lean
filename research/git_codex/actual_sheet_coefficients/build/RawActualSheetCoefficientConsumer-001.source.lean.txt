import ActualSheetCoefficients

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval BigOperators
namespace Poincare4D.ActualSheetCoefficients
open CleanSphereArcs SignedWhitneyFillings SmoothSignedWhitneyBoundaries
open ActualIntersectionSign TransverseSphereIntersections
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- Exact expanded original-input consumer; the computed sign and true
invertible derivative are OUTPUTS, with the original genuine chart germs. -/
theorem actualOriginalSheetCoefficientConsumer :
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] (f g : C(SphereTwo,X)),
    Injective f → Injective g →
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f → ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g →
    (∀ a, Injective (mfderiv (𝓡 2) (𝓡∂ 4) f a)) →
    (∀ b, Injective (mfderiv (𝓡 2) (𝓡∂ 4) g b)) →
    (∀ a b (h : f a=g b), SphereMeetTransverseAt (𝓡∂ 4) f g a b h) →
    (range f ∩ range g).Finite →
    (∀ x : ActualIntersection f g, actualSheetCoefficient f g x=1 ∨
      actualSheetCoefficient f g x= -1) ∧
    (∀ a b (h : f a=g b),
      ((firstSheetDerivative f a).coprod (-secondSheetDerivative f g a b h)).IsInvertible) ∧
    (∀ (x : ActualIntersection f g) a b (ha : f a=x.val) (hb : g b=x.val),
      actualSheetCoefficient f g x=meetingCoefficient f g a b (ha.trans hb.symm)) ∧
    (∀ a b (h : f a=g b),
      let A := firstSheetDerivative f a
      let B := secondSheetDerivative f g a b h
      let F := originalSheetGerm f a
      let G := originalSheetGerm g b
      let z := Fin.append (euclideanCoordinates2 (sourceCoordinate a))
        (euclideanCoordinates2 (sourceCoordinate b))
      HasFDerivAt F A (sourceCoordinate a) ∧ HasFDerivAt G B (sourceCoordinate b) ∧
      sheetDifference (coordinateSheet F) (coordinateSheet G) z=0 ∧
      derivativeMatrix (fderiv ℝ (sheetDifference (coordinateSheet F) (coordinateSheet G)) z)=
        jointMatrix (sheetDerivativeMatrix (coordinateDerivative A))
          (-sheetDerivativeMatrix (coordinateDerivative B)) ∧
      ((SignType.sign (derivativeMatrix (fderiv ℝ
        (sheetDifference (coordinateSheet F) (coordinateSheet G)) z)).det : SignType) : ℤ)=
          meetingCoefficient f g a b h)
 := actualOriginalSheetCoefficientTarget_holds

end Poincare4D.ActualSheetCoefficients
#print axioms Poincare4D.ActualSheetCoefficients.actualOriginalSheetCoefficientConsumer
