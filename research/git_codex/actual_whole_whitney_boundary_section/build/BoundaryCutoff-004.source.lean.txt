import EndpointCompatibility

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

/-- Actual FORWARD arc derivative, projected by the original second tube,
paired with the canonical original first-sheet normal. No chart orientation
or oriented intersection pairing is identified with this determinant here. -/
def forwardNormalDeterminant (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) : ℝ :=
  normalDet
    (mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
      (mfderiv 𝓘(ℝ,ℝ) JFour A.arcs.leftExtension t 1))
    (canonicalSecondNormalReading E t)

theorem zero_forward_determinant (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    {t : ℝ} (ht : t ∈ Ioo 0 (endpointRoom E)) :
    actualLowerDeterminant O T Q S a b A E t = forwardNormalDeterminant E t := by
  have htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [(zero_time ht).1.1,(zero_time ht).2,E.edges.F.width_pos]
  have hz := zero_lower_corner_axis_mem O T Q S a b A E.edges.F htime
  have hread := actual_first_arc_second_normal_reading O T Q S a b E.edges.F.C₀.chart
    A.arcs.leftExtension A.arcs.left_smooth t (E.edges.F.C₀.patch.curves_source t hz.1).1
  unfold actualLowerDeterminant forwardNormalDeterminant
  rw [hread]
  rfl

theorem zero_forward_sign (W : OpenWholeCollar O T Q S a b E)
    {t : ℝ} (ht : t ∈ Ioo 0 (endpointRoom E)) :
    (0 < zeroRatio E t ↔ 0 < forwardNormalDeterminant E t) ∧
    (zeroRatio E t < 0 ↔ forwardNormalDeterminant E t < 0) := by
  have hden := (zeroCornerDeterminantTarget_holds O T Q S a b A γL γR E W
    t (zero_time ht).1 (zero_time ht).2).1
  have he := zero_forward_determinant E ht
  change (0 < actualLowerDeterminant O T Q S a b A E t / _ ↔ _) ∧
    (actualLowerDeterminant O T Q S a b A E t / _ < 0 ↔ _)
  rw [he]
  refine ⟨div_pos_iff_of_pos_right hden,?_⟩
  rw [div_lt_iff₀ hden,zero_mul]

theorem one_forward_sign (_W : OpenWholeCollar O T Q S a b E)
    {t : ℝ} (ht : t ∈ Ioo (1-endpointRoom E) 1) :
    (0 < oneCornerDeterminantRatio E t ↔ forwardNormalDeterminant E t < 0) ∧
    (oneCornerDeterminantRatio E t < 0 ↔ 0 < forwardNormalDeterminant E t) := by
  have hav := actual_one_corner_velocity_ne_zero E t (one_time ht).1 (one_time ht).2
  have hd := normal_quarter_turn_det_pos hav
  have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [(one_time ht).1.2,(one_time ht).2,E.edges.F.width_pos]
  have hr := actual_one_corner_forward_reading E.edges.F t htime
  have he : forwardNormalDeterminant E t =
      -normalDet (oneCornerVelocity E t) (canonicalSecondNormalReading E t) := by
    unfold forwardNormalDeterminant
    rw [hr]
    change normalDet (-oneCornerVelocity E t) (canonicalSecondNormalReading E t) =
      -normalDet (oneCornerVelocity E t) (canonicalSecondNormalReading E t)
    simp only [normalDet,PiLp.neg_apply]
    ring
  constructor
  · exact actual_one_corner_ratio_forward_sign E t (one_time ht).1 (one_time ht).2
  · rw [he,neg_pos]
    unfold oneCornerDeterminantRatio
    rw [div_lt_iff₀ hd,zero_mul]

/-- The exact geometric input is EQUIVALENT to negative product of the
actual FORWARD determinant numerators, at the two explicit near-endpoint
physical times. The reversed one-corner source produces the minus sign.
No opposite original intersection-sign premise has been silently supplied. -/
theorem endpointCompatibility_iff_forward_product
    (W : OpenWholeCollar O T Q S a b E) :
    EndpointCompatibility E ↔
      forwardNormalDeterminant E (endpointRoom E/2) *
        forwardNormalDeterminant E (1-endpointRoom E/2) < 0 := by
  have hz := zero_forward_sign W (zero_midpoint_mem E)
  have ho := one_forward_sign W (one_midpoint_mem E)
  unfold EndpointCompatibility
  rw [mul_pos_iff,mul_neg_iff,hz.1,hz.2,ho.1,ho.2]

/-- Actual continuous transition used on both edges. It is identically zero
near each corner and identically one before the retained middle arc. -/
def cornerCutoff (ρ : ℝ) (t : ℝ) : ℝ := min 1 (max 0 (4*t/ρ-1))

theorem cornerCutoff_continuous (ρ : ℝ) : Continuous (cornerCutoff ρ) := by
  unfold cornerCutoff
  fun_prop

theorem cornerCutoff_mem (ρ t : ℝ) : cornerCutoff ρ t ∈ Icc (0:ℝ) 1 := by
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem cornerCutoff_zero {ρ t : ℝ} (hρ : 0 < ρ) (ht : t ≤ ρ/4) :
    cornerCutoff ρ t = 0 := by
  unfold cornerCutoff
  have h : 4*t/ρ-1 ≤ 0 := by
    have hh : 4*t ≤ ρ := by linarith
    have hd : 4*t/ρ ≤ 1 := (div_le_one hρ).mpr hh
    linarith
  rw [max_eq_left h,min_eq_right (by norm_num)]

theorem cornerCutoff_one {ρ t : ℝ} (hρ : 0 < ρ) (ht : ρ/2 ≤ t) :
    cornerCutoff ρ t = 1 := by
  unfold cornerCutoff
  have hh : 2*ρ ≤ 4*t := by linarith
  have hd : 2 ≤ 4*t/ρ := (le_div_iff₀ hρ).mpr hh
  have h : 1 ≤ max 0 (4*t/ρ-1) := le_trans (by linarith) (le_max_right _ _)
  exact min_eq_left h

end Poincare4D.ActualWholeWhitneyBoundarySection
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.endpointCompatibility_iff_forward_product
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.cornerCutoff_continuous
