import EndpointNativeContinuity

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEndpointWhitneyDeterminants
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualOneCornerLowerCoefficient
open ActualZeroCornerLowerDeterminant ActualZeroCornerSignConstancy
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}


theorem endpointRoom_pos (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    0 < endpointRoom E :=
  lt_min zero_lt_one (div_pos E.edges.F.width_pos (by norm_num))

theorem endpointDelta_zero_reading (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    {t : ℝ} (ht : t ∈ Ico 0 (endpointRoom E)) :
    endpointDelta E t = actualLowerDeterminant O T Q S a b A E t := by
  have hs : t < E.edges.F.width/8 := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.1,E.edges.F.width_pos]
  have hsrc := (E.edges.F.C₀.patch.curves_source t
    (zero_lower_corner_axis_mem O T Q S a b A E.edges.F htime).1).1
  unfold endpointDelta forwardNormalReading
  rw [actual_first_arc_second_normal_reading O T Q S a b E.edges.F.C₀.chart
    A.arcs.leftExtension A.arcs.left_smooth t hsrc]
  rfl

theorem endpointDelta_one_reading (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : 1-t < E.edges.F.width/8) :
    endpointDelta E t = -normalDet (oneCornerVelocity E t) (canonicalSecondNormalReading E t) := by
  have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.2,E.edges.F.width_pos]
  unfold endpointDelta forwardNormalReading
  rw [actual_one_corner_forward_reading E.edges.F t htime]
  change normalDet (-oneCornerVelocity E t) (canonicalSecondNormalReading E t) = _
  simp only [normalDet,PiLp.neg_apply]
  ring

theorem endpointDelta_nonzero_on_zero_room
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    (W : OpenWholeCollar O T Q S a b E) :
    ∀ t ∈ Ico 0 (endpointRoom E), endpointDelta E t ≠ 0 := by
  intro t ht
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    exact (actual_endpoint_determinants_ne_zero E).1
  · rw [endpointDelta_zero_reading E ht]
    exact actualLowerDeterminant_ne_zero_of_reading O T Q S a b
      (zeroCornerDeterminantTarget_holds O T Q S a b) A E W ⟨hp,ht.2⟩

theorem endpointDelta_nonzero_on_one_room
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    (W : OpenWholeCollar O T Q S a b E) :
    ∀ t ∈ Ioc (1-endpointRoom E) 1, endpointDelta E t ≠ 0 := by
  intro t ht
  rcases ht.2.eq_or_lt with he | hp
  · subst t
    exact (actual_endpoint_determinants_ne_zero E).2
  · have hη1 : endpointRoom E ≤ 1 := min_le_left _ _
    have hη8 : endpointRoom E ≤ E.edges.F.width/8 := min_le_right _ _
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],hp⟩
    have hs : 1-t < E.edges.F.width/8 := by linarith [ht.1]
    have hne := (actual_one_corner_determinant_ratio_comparison W t ht' hs).1
    rw [endpointDelta_one_reading E ht' hs]
    intro hz
    have hn : normalDet (oneCornerVelocity E t) (canonicalSecondNormalReading E t) = 0 :=
      neg_eq_zero.mp hz
    apply hne
    unfold oneCornerDeterminantRatio
    rw [hn,zero_div]

/-- The true endpoint and every near-corner physical point have the same sign. -/
theorem actual_endpoint_sign_products
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    (W : OpenWholeCollar O T Q S a b E) :
    (∀ t ∈ Ico 0 (endpointRoom E), 0 < endpointDelta E t * endpointDelta E 0) ∧
    (∀ t ∈ Ioc (1-endpointRoom E) 1, 0 < endpointDelta E t * endpointDelta E 1) := by
  have hη := endpointRoom_pos E
  have hc0 : (0:ℝ) ∈ Ico 0 (endpointRoom E) := ⟨le_rfl,hη⟩
  have hc1 : (1:ℝ) ∈ Ioc (1-endpointRoom E) 1 := ⟨by linarith,le_rfl⟩
  have hcont := actual_endpoint_continuity E
  constructor
  · rcases preconnected_nonzero_uniform_sign isPreconnected_Ico (endpointDelta E)
      hcont.1 (endpointDelta_nonzero_on_zero_room W) 0 hc0 with hp | hn
    · exact fun t ht => mul_pos (hp t ht) (hp 0 hc0)
    · exact fun t ht => mul_pos_of_neg_of_neg (hn t ht) (hn 0 hc0)
  · rcases preconnected_nonzero_uniform_sign isPreconnected_Ioc (endpointDelta E)
      hcont.2 (endpointDelta_nonzero_on_one_room W) 1 hc1 with hp | hn
    · exact fun t ht => mul_pos (hp t ht) (hp 1 hc1)
    · exact fun t ht => mul_pos_of_neg_of_neg (hn t ht) (hn 1 hc1)

end Poincare4D.ActualEndpointWhitneyDeterminants
#print axioms Poincare4D.ActualEndpointWhitneyDeterminants.actual_endpoint_sign_products
