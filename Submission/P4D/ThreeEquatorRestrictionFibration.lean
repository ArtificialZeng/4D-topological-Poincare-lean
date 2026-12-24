import Submission.P4D.Port436
import Submission.P4D.ThreeEquatorCoordinates

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Metric HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen RealInnerProductSpace
open LashofOriginalHigherEquatorComparison LashofHigherHandleTargets
open LashofThreeHandleGeometry LashofCompactNormalThickening
open LashofLocalGermRestriction LashofCofinalModelLift LashofThreeEquatorCoordinates

namespace LashofThreeEquatorRestrictionFibration

private theorem hemisphere_compact (v : Plane) :
    IsCompact (LashofAmbientStereographicChart.hemisphere (v:=v)) := by
  have hi : Continuous (fun x : Plane => ⟪v,x⟫) := continuous_const.inner continuous_id
  have hc : IsClosed (LashofAmbientStereographicChart.hemisphere (v:=v)) :=
    (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le hi continuous_const)
  exact (isCompact_sphere (0:Plane) 1).of_isClosed_subset hc
    (fun x hx => mem_sphere_zero_iff_norm.mpr hx.1)

private theorem equator_compact (v : Plane) :
    IsCompact (LashofAmbientStereographicChart.equator (v:=v)) := by
  have hc : IsClosed (LashofAmbientStereographicChart.equator (v:=v)) :=
    (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  exact (isCompact_sphere (0:Plane) 1).of_isClosed_subset hc
    (fun x hx => mem_sphere_zero_iff_norm.mpr hx.1)

/-- The already-proved original two-half lift remains valid after one free
normal direction is thinned to zero. The entire radial angular direction is
still present in Plane, so ambient germs remain four-dimensional. -/
theorem thin_semicircle_horn_lift (Q : Type) [TopologicalSpace Q] [T2Space Q]
    {v : Plane} (hv : ‖v‖ = 1) :
    HornRestrictionLifting (Plane × (ℝ × Free)) Q
      (thin (LashofAmbientStereographicChart.hemisphere (v:=v)) (closedBall (0:Free) 1))
      (thin (LashofAmbientStereographicChart.equator (v:=v)) (closedBall (0:Free) 1))
      (fun _ hx => ⟨⟨hx.1.1,hx.1.2.le⟩,hx.2⟩) := by
  let a : Plane ≃L[ℝ] (ℝ × Free) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Plane,LashofTwoHandleGeometry.Plane,Free])
  obtain ⟨H,hH⟩ := Poincare4D.NormedBallAmbientTransport.exists_homeomorph_closedUnitBall a
  have hp : closedBall (0:ℝ × Free) 1 = Icc (-1:ℝ) 1 ×ˢ closedBall (0:Free) 1 := by
    ext x
    simp only [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,max_le_iff,
      mem_prod,mem_Icc,abs_le]
  let e := (Homeomorph.refl Plane).prodCongr H
  have hK : e '' LashofHemisphereSelfChart.half (v:=v) (F:=Plane) =
      thick (LashofAmbientStereographicChart.hemisphere (v:=v)) (closedBall (0:Free) 1) := by
    change Prod.map id H '' _ = _
    rw [LashofHemisphereSelfChart.half,Set.prodMap_image_prod,image_id,hH,hp]
    rfl
  have hX : e '' LashofHemisphereSelfChart.seam (v:=v) (F:=Plane) =
      thick (LashofAmbientStereographicChart.equator (v:=v)) (closedBall (0:Free) 1) := by
    change Prod.map id H '' _ = _
    rw [LashofHemisphereSelfChart.seam,Set.prodMap_image_prod,image_id,hH,hp]
    rfl
  have hm := horn_lift_image _ (LashofOriginalHalfRestrictionFibration.two_half_horn_lift Q hv)
    e.toOpenPartialHomeomorph (subset_univ _)
  have hm' : HornRestrictionLifting (Plane × (ℝ × Free)) Q
      (thick (LashofAmbientStereographicChart.hemisphere (v:=v)) (closedBall (0:Free) 1))
      (thick (LashofAmbientStereographicChart.equator (v:=v)) (closedBall (0:Free) 1))
      (fun _ hx => ⟨⟨hx.1.1,hx.1.2.le⟩,hx.2⟩) := by
    simpa only [Homeomorph.toOpenPartialHomeomorph_apply,hK,hX] using hm
  exact horn_lift_of_cofinal _ _ hm'
    (compact_product_pair_cofinal (hemisphere_compact v) (equator_compact v)
      (isCompact_closedBall (0:Free) 1))

/-- Exact original negative second-coordinate half, with full original horn
and actual subequator germ. No residual geometric/filling input is supplied. -/
theorem negative_horn_lift (Q : Type) [TopologicalSpace Q] [T2Space Q] :
    HornRestrictionLifting Space Q threeSecondNegative threeSubEquator
      (fun _ hx => ⟨hx.1,hx.2.le⟩) := by
  exact LashofThinHandleLift.horn_lift_of_chart _ _ coordinates.toOpenPartialHomeomorph
    (subset_univ _) image_negative image_subequator
    (thin_semicircle_horn_lift Q LashofOriginalHigherHalves.twoPole_norm)

/-- Exact original positive second-coordinate half. -/
theorem positive_horn_lift (Q : Type) [TopologicalSpace Q] [T2Space Q] :
    HornRestrictionLifting Space Q threeSecondPositive threeSubEquator
      (fun _ hx => ⟨hx.1,hx.2.ge⟩) := by
  have hX : coordinates '' threeSubEquator =
      thin (LashofAmbientStereographicChart.equator (v:=-LashofOriginalHigherHalves.twoPole))
        (closedBall (0:Free) 1) := by
    rw [equator_neg]
    exact image_subequator
  exact LashofThinHandleLift.horn_lift_of_chart _ _ coordinates.toOpenPartialHomeomorph
    (subset_univ _) image_positive hX
    (thin_semicircle_horn_lift Q (show ‖-LashofOriginalHigherHalves.twoPole‖ = 1 by
      simpa using LashofOriginalHigherHalves.twoPole_norm))

/-- Original simplicial restriction, same original three-handle ambient space. -/
theorem negative_restriction_fibration (Q : Type) [TopologicalSpace Q] [T2Space Q] :
    Fibration (LashofRegularGermSSet.restriction (Q:=Q)
      (show threeSubEquator ⊆ threeSecondNegative from fun _ hx => ⟨hx.1,hx.2.le⟩)) :=
  LashofRegularGermSSet.restriction_fibration_of_standard_faces _
    (LashofLocalStandardFaces.of_horn_lift _ (negative_horn_lift Q))

/-- Original positive second-half restriction. -/
theorem positive_restriction_fibration (Q : Type) [TopologicalSpace Q] [T2Space Q] :
    Fibration (LashofRegularGermSSet.restriction (Q:=Q)
      (show threeSubEquator ⊆ threeSecondPositive from fun _ hx => ⟨hx.1,hx.2.ge⟩)) :=
  LashofRegularGermSSet.restriction_fibration_of_standard_faces _
    (LashofLocalStandardFaces.of_horn_lift _ (positive_horn_lift Q))

#print axioms hemisphere_compact
#print axioms equator_compact
#print axioms thin_semicircle_horn_lift
#print axioms negative_horn_lift
#print axioms positive_horn_lift
#print axioms negative_restriction_fibration
#print axioms positive_restriction_fibration
end LashofThreeEquatorRestrictionFibration
