import CoorientedBoundaryTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCoorientedBoundaryPair
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualEndpointWhitneyDeterminants
open ActualEndpointIntersectionCoefficients ActualSphereCoorientationIndex
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- Positive comparison products retain actual signs at both ends. -/
theorem negative_product_iff_of_positive_comparisons {u v x y : ℝ}
    (hux : 0 < u*x) (hvy : 0 < v*y) : u*v<0 ↔ x*y<0 := by
  rcases mul_pos_iff.mp hux with ⟨hu,hx⟩ | ⟨hu,hx⟩
  · rcases mul_pos_iff.mp hvy with ⟨hv,hy⟩ | ⟨hv,hy⟩
    · exact iff_of_false (not_lt_of_ge (mul_pos hu hv).le) (not_lt_of_ge (mul_pos hx hy).le)
    · exact iff_of_true (mul_neg_of_pos_of_neg hu hv) (mul_neg_of_pos_of_neg hx hy)
  · rcases mul_pos_iff.mp hvy with ⟨hv,hy⟩ | ⟨hv,hy⟩
    · exact iff_of_true (mul_neg_of_neg_of_pos hu hv) (mul_neg_of_neg_of_pos hx hy)
    · exact iff_of_false (not_lt_of_ge (mul_pos_of_neg_of_neg hu hv).le)
        (not_lt_of_ge (mul_pos_of_neg_of_neg hx hy).le)

/-- Integer signs are the actual signs, not independently chosen ±1 labels. -/
theorem integer_sign_cancel_iff {x y : ℝ} (hx : x≠0) (hy : y≠0) :
    integerSign x + integerSign y = 0 ↔ x*y<0 := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · rcases lt_or_gt_of_ne hy with hm | hq
    · have hprod := mul_pos_of_neg_of_neg hn hm
      simp [integerSign,sign_neg hn,sign_neg hm,not_lt_of_ge hprod.le]
    · have hprod := mul_neg_of_neg_of_pos hn hq
      simp [integerSign,sign_neg hn,sign_pos hq,hprod]
  · rcases lt_or_gt_of_ne hy with hm | hq
    · have hprod := mul_neg_of_pos_of_neg hp hm
      simp [integerSign,sign_pos hp,sign_neg hm,hprod]
    · have hprod := mul_pos hp hq
      simp [integerSign,sign_pos hp,sign_pos hq,not_lt_of_ge hprod.le]

theorem actual_forward_eq_endpoint (t : ℝ) :
    forwardNormalDeterminant E t = endpointDelta E t := rfl

/-- The physical near-corner windows lie inside the actual endpoint-continuity rooms. -/
theorem near_times_in_endpoint_rooms :
    ActualWholeWhitneyBoundarySection.endpointRoom E/2 ∈
      Ico (0:ℝ) (ActualEndpointWhitneyDeterminants.endpointRoom E) ∧
    1-ActualWholeWhitneyBoundarySection.endpointRoom E/2 ∈
      Ioc (1-ActualEndpointWhitneyDeterminants.endpointRoom E) 1 := by
  have hp := ActualWholeWhitneyBoundarySection.endpointRoom_pos E
  have hq := ActualWholeWhitneyBoundarySection.endpointRoom_le_quarter E
  have he := ActualWholeWhitneyBoundarySection.endpointRoom_lt_eighth E
  have hu : ActualWholeWhitneyBoundarySection.endpointRoom E/2 <
      ActualEndpointWhitneyDeterminants.endpointRoom E := by
    apply lt_min
    · linarith
    · linarith
  exact ⟨⟨by linarith,hu⟩,⟨by linarith,by linarith⟩⟩

theorem compatibility_iff_original_endpoint_product
    (W : OpenWholeCollar O T Q S a b E) :
    EndpointCompatibility E ↔ endpointDelta E 0 * endpointDelta E 1 < 0 := by
  rw [endpointCompatibility_iff_forward_product W]
  rw [actual_forward_eq_endpoint,actual_forward_eq_endpoint]
  have hs := actual_endpoint_sign_products W
  exact negative_product_iff_of_positive_comparisons
    (hs.1 _ near_times_in_endpoint_rooms.1) (hs.2 _ near_times_in_endpoint_rooms.2)

/-- Exact original-pair criterion. The local cooriented cancellation remains
visible; global oriented/group-ring cancellation is a separate producer. -/
theorem actualBoundaryCoorientedPairTarget_holds
    (W : OpenWholeCollar O T Q S a b E) : actualBoundaryCoorientedPairTarget W := by
  have h := compatibility_iff_original_endpoint_product W
  refine ⟨h,?_⟩
  unfold actualCoorientedArcIndex
  rw [original_arcReadingDet_eq_endpointDelta E 0,original_arcReadingDet_eq_endpointDelta E 1]
  have hn := actual_endpoint_determinants_ne_zero E
  exact h.trans (integer_sign_cancel_iff hn.1 hn.2).symm

end Poincare4D.ActualCoorientedBoundaryPair
#print axioms Poincare4D.ActualCoorientedBoundaryPair.actualBoundaryCoorientedPairTarget_holds
