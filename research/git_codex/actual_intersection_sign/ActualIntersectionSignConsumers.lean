import ActualIntersectionSignEuclidean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIntersectionSign

/-- Exact frozen algebra contract, with no additional data. -/
theorem exactAlgebraConsumer : localSignAlgebraTarget := localSignAlgebraTarget_holds
/-- Exact frozen ordinary coordinate derivative contract, with no additional data. -/
theorem exactCoordinateDerivativeConsumer : localSheetDifferenceTarget := localSheetDifferenceTarget_holds
/-- Exact frozen E2/E4 derivative and intersection-sign contract. -/
theorem exactEuclideanDerivativeConsumer : euclideanSheetDifferenceTarget :=
  euclideanSheetDifferenceTarget_holds

/-- Actual meeting consumer: the SAME coordinate difference vanishes at the
actual equal sheet values, and its invertible actual derivative supplies its
computed local intersection coefficient, rather than an assigned sign. -/
theorem actualEuclideanMeetingCoefficient
    (f g : E2 → E4) (A B : E2 →L[ℝ] E4) (u v : E2)
    (hf : HasFDerivAt f A u) (hg : HasFDerivAt g B v)
    (hmeet : f u = g v) (hD : (A.coprod (-B)).IsInvertible) :
    let Ac := sheetDerivativeMatrix (coordinateDerivative A)
    let Bc := sheetDerivativeMatrix (coordinateDerivative B)
    let z := Fin.append (euclideanCoordinates2 u) (euclideanCoordinates2 v)
    sheetDifference (coordinateSheet f) (coordinateSheet g) z = 0 ∧
    ((SignType.sign (derivativeMatrix (fderiv ℝ
      (sheetDifference (coordinateSheet f) (coordinateSheet g)) z)).det : SignType) : ℤ) =
        localSign Ac Bc ∧
    (localSign Ac Bc = 1 ∨ localSign Ac Bc = -1) := by
  have h := euclideanSheetDifferenceTarget_holds f g A B u v hf hg hD
  refine ⟨?_, h.2.2.2.1, h.2.2.2.2⟩
  simp [sheetDifference, coordinateSheet, hmeet]

#print axioms localSignAlgebraTarget_holds
#print axioms localSheetDifferenceTarget_holds
#print axioms sheetDifference_hasStrictFDerivAt
#print axioms euclideanSheetDifferenceTarget_holds
#print axioms actualEuclideanMeetingCoefficient
#print actualEuclideanMeetingCoefficient

end Poincare4D.ActualIntersectionSign
