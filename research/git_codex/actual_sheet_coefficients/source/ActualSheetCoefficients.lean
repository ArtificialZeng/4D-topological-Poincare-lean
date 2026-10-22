import ActualSheetDerivatives

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualSheetCoefficients
open CleanSphereArcs SignedWhitneyFillings SmoothSignedWhitneyBoundaries
open ActualIntersectionSign TransverseSphereIntersections
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [IsManifold (𝓡∂ 4) ∞ X]

/-- Root's local result is applied to the GENUINE original sheet germs,
not to replacement linear maps or an assumed invertible coordinate matrix. -/
theorem actual_meeting_coefficient_packet (f g : C(SphereTwo,X))
    (hfs : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f) (hgs : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g)
    (hfr : ∀ a, Injective (mfderiv (𝓡 2) (𝓡∂ 4) f a))
    (hgr : ∀ b, Injective (mfderiv (𝓡 2) (𝓡∂ 4) g b))
    (htrans : ∀ a b (h : f a=g b), SphereMeetTransverseAt (𝓡∂ 4) f g a b h)
    (a b : SphereTwo) (h : f a=g b) :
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
        meetingCoefficient f g a b h ∧
    (meetingCoefficient f g a b h=1 ∨ meetingCoefficient f g a b h= -1) := by
  have hF := originalSheetGerm_hasFDerivAt f hfs a
  have hG : HasFDerivAt (originalSheetGerm g b)
      (secondSheetDerivative f g a b h) (sourceCoordinate b) := by
    rw [secondSheetDerivative_eq_first]
    exact originalSheetGerm_hasFDerivAt g hgs b
  have hD := meeting_difference_invertible f g a b h (hfr a) (hgr b) (htrans a b h)
  have hm := actualEuclideanMeetingCoefficient _ _ _ _ _ _ hF hG
    (originalSheetGerm_meeting f g a b h) hD
  have hd := euclideanSheetDifferenceTarget_holds _ _ _ _ _ _ hF hG hD
  exact ⟨hF,hG,hm.1,hd.2.1,hm.2.1,hm.2.2⟩

theorem actualOriginalSheetCoefficientTarget_holds : actualOriginalSheetCoefficientTarget := by
  intro X _ _ _ _ f g hf hg hfs hgs hfr hgr htrans _hfinite
  have hp := actual_meeting_coefficient_packet f g hfs hgs hfr hgr htrans
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    exact (hp (leftPreimage f g x).val (rightPreimage f g x).val
      (actualMeetingEquality f g x)).2.2.2.2.2
  · intro a b h
    exact meeting_difference_invertible f g a b h (hfr a) (hgr b) (htrans a b h)
  · exact actual_coefficient_preimage_independent f g hf hg
  · intro a b h
    have hh := hp a b h
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1⟩

end Poincare4D.ActualSheetCoefficients

#print axioms Poincare4D.ActualSheetCoefficients.actualOriginalSheetCoefficientTarget_holds
