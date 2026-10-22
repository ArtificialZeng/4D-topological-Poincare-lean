import WholeBoundaryTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeWhitneyBoundarySection
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

theorem endpointRoom_pos (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    0 < endpointRoom E :=
  lt_min (by norm_num) (div_pos E.edges.F.width_pos (by norm_num))

theorem endpointRoom_le_quarter (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    endpointRoom E ≤ 1/4 := min_le_left _ _

theorem endpointRoom_lt_eighth (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    endpointRoom E < E.edges.F.width/8 := by
  have h := min_le_right (1/4 : ℝ) (E.edges.F.width/16)
  change endpointRoom E ≤ E.edges.F.width/16 at h
  linarith [E.edges.F.width_pos]

theorem zero_time {t : ℝ} (ht : t ∈ Ioo 0 (endpointRoom E)) :
    t ∈ Ioo (0:ℝ) 1 ∧ t < E.edges.F.width/8 := by
  have hq := endpointRoom_le_quarter E
  have he := endpointRoom_lt_eighth E
  exact ⟨⟨ht.1,by linarith [ht.2]⟩,lt_trans ht.2 he⟩

theorem one_time {t : ℝ} (ht : t ∈ Ioo (1-endpointRoom E) 1) :
    t ∈ Ioo (0:ℝ) 1 ∧ 1-t < E.edges.F.width/8 := by
  have hq := endpointRoom_le_quarter E
  have he := endpointRoom_lt_eighth E
  exact ⟨⟨by linarith [ht.1],ht.2⟩,by linarith [ht.1]⟩

theorem zero_midpoint_mem (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    endpointRoom E/2 ∈ Ioo (0:ℝ) (endpointRoom E) := by
  constructor <;> linarith [endpointRoom_pos E]

theorem one_midpoint_mem (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    1-endpointRoom E/2 ∈ Ioo (1-endpointRoom E) 1 := by
  constructor <;> linarith [endpointRoom_pos E]

/-- Both coefficient identities are for the original old corner column 1. -/
theorem actual_zero_ratio_comparison (W : OpenWholeCollar O T Q S a b E)
    {t : ℝ} (ht : t ∈ Ioo 0 (endpointRoom E)) :
    zeroRatio E t ≠ 0 ∧ canonicalLowerClass W t (zero_time ht).1 =
      zeroRatio E t • zeroCornerLowerClass W t (zero_time ht).1 (zero_time ht).2 := by
  obtain ⟨_,c,hc,_⟩ := zeroCornerDeterminantTarget_holds O T Q S a b A γL γR E W
    t (zero_time ht).1 (zero_time ht).2
  have he : c = zeroRatio E t := hc.2.2.1
  exact he ▸ ⟨hc.1,hc.2.1⟩

theorem actual_one_ratio_comparison (W : OpenWholeCollar O T Q S a b E)
    {t : ℝ} (ht : t ∈ Ioo (1-endpointRoom E) 1) :
    oneCornerDeterminantRatio E t ≠ 0 ∧ canonicalLowerClass W t (one_time ht).1 =
      oneCornerDeterminantRatio E t •
        oneCornerLowerClass W t (one_time ht).1 (one_time ht).2 :=
  actual_one_corner_determinant_ratio_comparison W t (one_time ht).1 (one_time ht).2

theorem zero_ratio_uniform_sign (W : OpenWholeCollar O T Q S a b E) :
    (∀ t ∈ Ioo 0 (endpointRoom E), 0 < zeroRatio E t) ∨
    (∀ t ∈ Ioo 0 (endpointRoom E), zeroRatio E t < 0) := by
  obtain ⟨_,_,_,_,hs⟩ := zeroCornerSignConstancyTarget_holds O T Q S a b A γL γR E W
  have hsub : Ioo 0 (endpointRoom E) ⊆ Ioo (0:ℝ) (min 1 (E.edges.F.width/8)) := by
    intro t ht
    exact ⟨ht.1,lt_min (zero_time ht).1.2 (zero_time ht).2⟩
  have hden : ∀ t ∈ Ioo 0 (endpointRoom E), 0 <
      normalDet (firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension t)
        (normalQuarterTurn (firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension t)) := by
    intro t ht
    exact (zeroCornerDeterminantTarget_holds O T Q S a b A γL γR E W
      t (zero_time ht).1 (zero_time ht).2).1
  rcases hs with hp | hn
  · exact Or.inl (fun t ht => div_pos (hp t (hsub ht)) (hden t ht))
  · exact Or.inr (fun t ht => div_neg_of_neg_of_pos (hn t (hsub ht)) (hden t ht))

/-- Near-one constancy uses actual native continuity and connectedness of
its literal reversed-time corner room. There is no positivity input. -/
theorem one_ratio_uniform_sign (W : OpenWholeCollar O T Q S a b E) :
    (∀ t ∈ Ioo (1-endpointRoom E) 1, 0 < oneCornerDeterminantRatio E t) ∨
    (∀ t ∈ Ioo (1-endpointRoom E) 1, oneCornerDeterminantRatio E t < 0) := by
  apply preconnected_nonzero_uniform_sign isPreconnected_Ioo
    (oneCornerDeterminantRatio E) _ _ (1-endpointRoom E/2) (one_midpoint_mem E)
  · intro t ht
    exact (oneCornerDeterminantRatio_continuousAt E t (one_time ht).1
      (one_time ht).2).continuousWithinAt
  · intro t ht
    exact (actual_one_ratio_comparison W ht).1

/-- A SINGLE sign for the SAME canonical lower field works at BOTH original
corners. Compatibility compares literal computed coefficients, not a desired
section. Uniform signs are derived from actual continuous nonzero geometry. -/
theorem compatible_single_sign (W : OpenWholeCollar O T Q S a b E)
    (h : EndpointCompatibility E) :
    ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧
      (∀ t ∈ Ioo 0 (endpointRoom E), 0 < ε * zeroRatio E t) ∧
      (∀ t ∈ Ioo (1-endpointRoom E) 1, 0 < ε * oneCornerDeterminantRatio E t) := by
  have h0 := zero_midpoint_mem E
  have h1 := one_midpoint_mem E
  rcases zero_ratio_uniform_sign W with hp | hn
  · rcases one_ratio_uniform_sign W with hq | hm
    · exact ⟨1,Or.inl rfl,by simpa using hp,by simpa using hq⟩
    · have hc := mul_neg_of_pos_of_neg (hp _ h0) (hm _ h1)
      exact False.elim ((not_lt_of_ge hc.le) h)
  · rcases one_ratio_uniform_sign W with hq | hm
    · have hc := mul_neg_of_neg_of_pos (hn _ h0) (hq _ h1)
      exact False.elim ((not_lt_of_ge hc.le) h)
    · refine ⟨-1,Or.inr rfl,?_,?_⟩
      · intro t ht
        simpa only [neg_one_mul] using neg_pos.mpr (hn t ht)
      · intro t ht
        simpa only [neg_one_mul] using neg_pos.mpr (hm t ht)

/-- The stated compatibility is also NECESSARY for such a common sign;
it is not a superfluous or vacuous successful-construction assumption. -/
theorem endpointCompatibility_iff_single_sign (W : OpenWholeCollar O T Q S a b E) :
    EndpointCompatibility E ↔ ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧
      (∀ t ∈ Ioo 0 (endpointRoom E), 0 < ε * zeroRatio E t) ∧
      (∀ t ∈ Ioo (1-endpointRoom E) 1, 0 < ε * oneCornerDeterminantRatio E t) := by
  refine ⟨compatible_single_sign W,?_⟩
  rintro ⟨ε,hε,h0,h1⟩
  have hz := h0 _ (zero_midpoint_mem E)
  have ho := h1 _ (one_midpoint_mem E)
  change 0 < zeroRatio E (endpointRoom E/2) * oneCornerDeterminantRatio E (1-endpointRoom E/2)
  rcases hε with rfl | rfl
  · simpa only [one_mul] using mul_pos hz ho
  · simpa only [neg_one_mul,neg_mul_neg] using mul_pos hz ho

end Poincare4D.ActualWholeWhitneyBoundarySection
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.compatible_single_sign
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.endpointCompatibility_iff_single_sign
