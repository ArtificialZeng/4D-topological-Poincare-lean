import Submission.P4D.Port436
import Submission.P4D.LowerHandleRectangles
import Submission.P4D.OriginalHigherHalves

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open LashofHigherHandleTargets LashofOriginalHigherHalves

namespace LashofOriginalHalfRestrictionFibration

private def twoAngular {v : LashofTwoHandleGeometry.Plane} (hv : ‖v‖ = 1) :
    ℝ ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ := by
  letI : Fact (Module.finrank ℝ LashofTwoHandleGeometry.Plane = 1+1) :=
    ⟨by simp [LashofTwoHandleGeometry.Plane]⟩
  exact (OrthonormalBasis.singleton (Fin 1) ℝ).repr.trans
    (OrthonormalBasis.fromOrthogonalSpanSingleton 1
      (norm_ne_zero_iff.mp (by rw [hv]; norm_num))).repr.symm

private def threeAngular {v : LashofThreeHandleGeometry.Side} (hv : ‖v‖ = 1) :
    LashofTwoHandleGeometry.Plane ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ := by
  letI : Fact (Module.finrank ℝ LashofThreeHandleGeometry.Side = 2+1) :=
    ⟨by simp [LashofThreeHandleGeometry.Side]⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (norm_ne_zero_iff.mp (by rw [hv]; norm_num))).repr.symm

/-- Genuine lift for either unit-pole two-handle hemisphere, produced from
the actual one-handle theorem and the proved positive normal thickening. -/
theorem two_half_horn_lift (Q : Type) [TopologicalSpace Q] [T2Space Q]
    {v : LashofTwoHandleGeometry.Plane} (hv : ‖v‖ = 1) :
    LashofLocalGermRestriction.HornRestrictionLifting LashofTwoHandleGeometry.Space Q
      (LashofHemisphereSelfChart.half (v:=v)) (LashofHemisphereSelfChart.seam (v:=v))
      (fun _ hx => ⟨⟨hx.1.1,hx.1.2.le⟩,hx.2⟩) := by
  obtain ⟨e,hK,hX⟩ := LashofLowerHandleRectangles.exists_one_coordinates
  exact LashofThinHandleLift.half_horn_lift hv (twoAngular hv) _
    (LashofLocalGermRestriction.index_one Q) e hK hX

/-- Genuine lift for either unit-pole three-handle hemisphere, produced from
the actual two-handle theorem without assuming its thin-pair analogue. -/
theorem three_half_horn_lift (Q : Type) [TopologicalSpace Q] [T2Space Q]
    {v : LashofThreeHandleGeometry.Side} (hv : ‖v‖ = 1) :
    LashofLocalGermRestriction.HornRestrictionLifting LashofThreeHandleGeometry.Space Q
      (LashofHemisphereSelfChart.half (v:=v)) (LashofHemisphereSelfChart.seam (v:=v))
      (fun _ hx => ⟨⟨hx.1.1,hx.1.2.le⟩,hx.2⟩) := by
  obtain ⟨e,hK,hX⟩ := LashofLowerHandleRectangles.exists_two_coordinates
  exact LashofThinHandleLift.half_horn_lift hv (threeAngular hv) _
    (LashofLocalGermRestriction.index_two Q) e hK hX

private theorem two_negative_seam :
    LashofHemisphereSelfChart.seam (v:=twoPole) (F:=LashofTwoHandleGeometry.Plane) = twoEquator := by
  ext x
  simp only [LashofHemisphereSelfChart.seam,LashofAmbientStereographicChart.equator,twoEquator,
    LashofTwoHandleGeometry.attaching,mem_prod,mem_ofPred_eq,mem_closedBall_zero_iff,twoPole,
    EuclideanSpace.inner_single_left,map_one,one_mul]
  tauto

private theorem two_positive_seam :
    LashofHemisphereSelfChart.seam (v:=-twoPole) (F:=LashofTwoHandleGeometry.Plane) = twoEquator := by
  ext x
  simp only [LashofHemisphereSelfChart.seam,LashofAmbientStereographicChart.equator,twoEquator,
    LashofTwoHandleGeometry.attaching,mem_prod,mem_ofPred_eq,mem_closedBall_zero_iff,twoPole,
    inner_neg_left,EuclideanSpace.inner_single_left,map_one,one_mul,neg_eq_zero]
  tauto

private theorem three_negative_seam :
    LashofHemisphereSelfChart.seam (v:=threePole) (F:=LashofThreeHandleGeometry.Free) = threeEquator := by
  ext x
  simp only [LashofHemisphereSelfChart.seam,LashofAmbientStereographicChart.equator,threeEquator,
    LashofThreeHandleGeometry.attaching,mem_prod,mem_ofPred_eq,mem_closedBall_zero_iff,threePole,
    EuclideanSpace.inner_single_left,map_one,one_mul]
  tauto

private theorem three_positive_seam :
    LashofHemisphereSelfChart.seam (v:=-threePole) (F:=LashofThreeHandleGeometry.Free) = threeEquator := by
  ext x
  simp only [LashofHemisphereSelfChart.seam,LashofAmbientStereographicChart.equator,threeEquator,
    LashofThreeHandleGeometry.attaching,mem_prod,mem_ofPred_eq,mem_closedBall_zero_iff,threePole,
    inner_neg_left,EuclideanSpace.inner_single_left,map_one,one_mul,neg_eq_zero]
  tauto

/-- Literal original negative two-half restriction, not a model replacement. -/
theorem two_negative_restriction_fibration (Q : Type) [TopologicalSpace Q] [T2Space Q] :
    Fibration (LashofRegularGermSSet.restriction (Q:=Q)
      (show twoEquator ⊆ twoNegative from fun _ hx => ⟨hx.1,hx.2.le⟩)) := by
  apply LashofRegularGermSSet.restriction_fibration_of_standard_faces
  apply LashofLocalStandardFaces.of_horn_lift
  simpa only [half_eq_twoNegative,two_negative_seam] using two_half_horn_lift Q twoPole_norm

/-- Literal original positive two-half restriction. -/
theorem two_positive_restriction_fibration (Q : Type) [TopologicalSpace Q] [T2Space Q] :
    Fibration (LashofRegularGermSSet.restriction (Q:=Q)
      (show twoEquator ⊆ twoPositive from fun _ hx => ⟨hx.1,hx.2.ge⟩)) := by
  apply LashofRegularGermSSet.restriction_fibration_of_standard_faces
  apply LashofLocalStandardFaces.of_horn_lift
  simpa only [half_eq_twoPositive,two_positive_seam] using
    two_half_horn_lift Q (show ‖-twoPole‖ = 1 by simpa using twoPole_norm)

/-- Literal original negative three-half restriction. -/
theorem three_negative_restriction_fibration (Q : Type) [TopologicalSpace Q] [T2Space Q] :
    Fibration (LashofRegularGermSSet.restriction (Q:=Q)
      (show threeEquator ⊆ threeNegative from fun _ hx => ⟨hx.1,hx.2.le⟩)) := by
  apply LashofRegularGermSSet.restriction_fibration_of_standard_faces
  apply LashofLocalStandardFaces.of_horn_lift
  simpa only [half_eq_threeNegative,three_negative_seam] using three_half_horn_lift Q threePole_norm

/-- Literal original positive three-half restriction. -/
theorem three_positive_restriction_fibration (Q : Type) [TopologicalSpace Q] [T2Space Q] :
    Fibration (LashofRegularGermSSet.restriction (Q:=Q)
      (show threeEquator ⊆ threePositive from fun _ hx => ⟨hx.1,hx.2.ge⟩)) := by
  apply LashofRegularGermSSet.restriction_fibration_of_standard_faces
  apply LashofLocalStandardFaces.of_horn_lift
  simpa only [half_eq_threePositive,three_positive_seam] using
    three_half_horn_lift Q (show ‖-threePole‖ = 1 by simpa using threePole_norm)

#print axioms twoAngular
#print axioms threeAngular
#print axioms two_half_horn_lift
#print axioms three_half_horn_lift
#print axioms two_negative_seam
#print axioms two_positive_seam
#print axioms three_negative_seam
#print axioms three_positive_seam
#print axioms two_negative_restriction_fibration
#print axioms two_positive_restriction_fibration
#print axioms three_negative_restriction_fibration
#print axioms three_positive_restriction_fibration
end LashofOriginalHalfRestrictionFibration
