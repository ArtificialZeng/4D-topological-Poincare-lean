import EndpointNonzero

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWhitneyEndpointSignedMeeting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch ActualWholeWhitneyBoundarySection
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

theorem zero_forward_ne_zero (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) {t : ℝ} (ht : t∈Ioo 0 (endpointRoom E)) :
    forwardNormalDeterminant E t≠0 := by
  have hs := zero_forward_sign W ht
  rcases ((actual_zero_ratio_comparison W ht).1).lt_or_gt with hn | hp
  · exact ne_of_lt (hs.2.mp hn)
  · exact ne_of_gt (hs.1.mp hp)

theorem one_forward_ne_zero (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) {t : ℝ} (ht : t∈Ioo (1-endpointRoom E) 1) :
    forwardNormalDeterminant E t≠0 := by
  have hs := one_forward_sign W ht
  rcases ((actual_one_ratio_comparison W ht).1).lt_or_gt with hn | hp
  · exact ne_of_gt (hs.2.mp hn)
  · exact ne_of_lt (hs.1.mp hp)

theorem zero_closed_forward_continuous
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ContinuousOn (forwardNormalDeterminant E) (Ico 0 (endpointRoom E)) := by
  intro t ht
  have htime : t∈Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.1,ht.2,endpointRoom_lt_eighth E,E.edges.F.width_pos]
  have hz := zero_lower_corner_axis_mem O T Q S a b A E.edges.F htime
  have hQ : A.arcs.leftExtension t∈Q :=
    (E.edges.F.C₀.chart.source_subset (E.edges.F.C₀.patch.curves_source t hz.1).1).2
  exact (forward_normal_determinant_continuousAt_in_tube E t hQ).continuousWithinAt

theorem one_closed_forward_continuous
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ContinuousOn (forwardNormalDeterminant E) (Ioc (1-endpointRoom E) 1) := by
  intro t ht
  have htime : 1-t∈Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.1,ht.2,endpointRoom_lt_eighth E,E.edges.F.width_pos]
  have hz := one_lower_corner_axis_mem E.edges.F htime
  have hsrc : A.arcs.leftExtension t∈E.edges.F.C₁.chart.chart.source := by
    simpa only [sub_sub_cancel] using (E.edges.F.C₁.patch.curves_source (1-t) hz.1).1
  have hQ : A.arcs.leftExtension t∈Q := (E.edges.F.C₁.chart.source_subset hsrc).2
  exact (forward_normal_determinant_continuousAt_in_tube E t hQ).continuousWithinAt

/-- Actual endpoint and the old fixed near-zero sample have the same nonzero sign. -/
theorem zero_endpoint_sample_product_pos
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) :
    0<forwardNormalDeterminant E 0 * forwardNormalDeterminant E (endpointRoom E/2) := by
  have h0 : (0:ℝ)∈Ico 0 (endpointRoom E) := ⟨le_rfl,endpointRoom_pos E⟩
  have hm : endpointRoom E/2∈Ico 0 (endpointRoom E) :=
    ⟨(zero_midpoint_mem E).1.le,(zero_midpoint_mem E).2⟩
  have hn : ∀ t∈Ico 0 (endpointRoom E),forwardNormalDeterminant E t≠0 := by
    intro t ht
    by_cases he : t=0
    · rw [he]
      exact (actual_endpoint_forward_determinants_ne_zero E).1
    · exact zero_forward_ne_zero E W ⟨(lt_or_eq_of_le ht.1).resolve_right (Ne.symm he),ht.2⟩
  rcases preconnected_nonzero_uniform_sign isPreconnected_Ico (forwardNormalDeterminant E)
    (zero_closed_forward_continuous E) hn 0 h0 with hp | hmneg
  · exact mul_pos (hp 0 h0) (hp _ hm)
  · exact mul_pos_of_neg_of_neg (hmneg 0 h0) (hmneg _ hm)

/-- Actual endpoint and old reversed-corner sample have the same forward sign. -/
theorem one_endpoint_sample_product_pos
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) :
    0<forwardNormalDeterminant E 1 * forwardNormalDeterminant E (1-endpointRoom E/2) := by
  have h1 : (1:ℝ)∈Ioc (1-endpointRoom E) 1 := ⟨by linarith [endpointRoom_pos E],le_rfl⟩
  have hm : 1-endpointRoom E/2∈Ioc (1-endpointRoom E) 1 :=
    ⟨(one_midpoint_mem E).1,(one_midpoint_mem E).2.le⟩
  have hn : ∀ t∈Ioc (1-endpointRoom E) 1,forwardNormalDeterminant E t≠0 := by
    intro t ht
    by_cases he : t=1
    · rw [he]
      exact (actual_endpoint_forward_determinants_ne_zero E).2
    · exact one_forward_ne_zero E W ⟨ht.1,(lt_or_eq_of_le ht.2).resolve_right he⟩
  rcases preconnected_nonzero_uniform_sign isPreconnected_Ioc (forwardNormalDeterminant E)
    (one_closed_forward_continuous E) hn 1 h1 with hp | hmneg
  · exact mul_pos (hp 1 h1) (hp _ hm)
  · exact mul_pos_of_neg_of_neg (hmneg 1 h1) (hmneg _ hm)

theorem negative_product_iff_of_same_sign_pairs (a b c d : ℝ)
    (hab : 0<a*b) (hcd : 0<c*d) : a*c<0 ↔ b*d<0 := by
  have he : (a*c)*(b*d)=(a*b)*(c*d) := by ring
  have h : 0<(a*c)*(b*d) := by
    rw [he]
    exact mul_pos hab hcd
  rcases mul_pos_iff.mp h with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact ⟨fun hn => False.elim ((not_lt_of_ge h0.le) hn),
      fun hn => False.elim ((not_lt_of_ge h1.le) hn)⟩
  · exact ⟨fun _ => h1,fun _ => h0⟩

/-- The actual endpoint determinant product, with the true original corner reversal. -/
theorem endpoint_compatibility_iff_actual_endpoint_product
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) :
    EndpointCompatibility E ↔
      forwardNormalDeterminant E 0 * forwardNormalDeterminant E 1<0 := by
  rw [endpointCompatibility_iff_forward_product W]
  exact (negative_product_iff_of_same_sign_pairs _ _ _ _
    (zero_endpoint_sample_product_pos E W) (one_endpoint_sample_product_pos E W)).symm

end Poincare4D.ActualWhitneyEndpointSignedMeeting
#print axioms Poincare4D.ActualWhitneyEndpointSignedMeeting.endpoint_compatibility_iff_actual_endpoint_product
