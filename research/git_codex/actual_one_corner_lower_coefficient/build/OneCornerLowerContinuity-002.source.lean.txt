import OneCornerLowerDeterminant

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOneCornerLowerCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Continuity of the actual second normal reading is proved through the
REAL native tangent map, using the original open tube source at this point. -/
theorem canonicalSecondNormalReading_continuousAt
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    ContinuousAt (canonicalSecondNormalReading E) t := by
  have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.2,E.edges.F.width_pos]
  have hz := one_lower_corner_axis_mem E.edges.F htime
  have hsrc : A.arcs.leftExtension t ∈ E.edges.F.C₁.chart.chart.source := by
    simpa only [sub_sub_cancel] using (E.edges.F.C₁.patch.curves_source (1-t) hz.1).1
  have hQ : normalSlice O T a (γL t) ∈ Q := by
    rw [E.edges.F.left_arc]
    exact (E.edges.F.C₁.chart.source_subset hsrc).2
  let u : ℝ → TangentBundle (𝓡∂ 4) X := fun q =>
    ⟨normalSlice O T a (γL q),
      lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) q⟩
  have hu : Continuous u := actual_lower_native_lift_continuous O T a γL _
    (CanonicalSphereArcNormal.canonicalNativeNormal_continuous γL (actual_ribbon_curve_smooth E.edges.F.P))
  have hN : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2) ∞ (ambientNormal Q S) (u t).1 :=
    ambientNormal_smoothAt Q S hQ
  have hsnd : Continuous (fun p : TangentBundle 𝓘(ℝ,E2) E2 => p.2) :=
    (contMDiff_snd_tangentBundle_modelSpace E2 𝓘(ℝ,E2) (n:=∞)).continuous
  have hh := hsnd.continuousAt.comp
    ((hN.continuousAt_tangentMap (x₀:=u t) (by simp)).comp hu.continuousAt)
  convert hh using 1
  funext q
  change mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension q)
    (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) q) =
      mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a (γL q))
        (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) q)
  rw [E.edges.F.left_arc]

theorem oneCornerVelocity_continuousAt (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    ContinuousAt (oneCornerVelocity E) t := by
  have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.2,E.edges.F.width_pos]
  have hz := one_lower_corner_axis_mem E.edges.F htime
  have hs : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun σ => A.arcs.leftExtension (1-σ)) :=
    A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id)
  have h := firstCoordinateVelocity_continuousOn O T Q S a b E.edges.F.C₁.chart
    (fun σ => A.arcs.leftExtension (1-σ)) hs isOpen_Ioo
    (fun q hq => (E.edges.F.C₁.patch.curves_source q hq).1)
  have hc : ContinuousAt (firstCoordinateVelocity O T Q S a b E.edges.F.C₁.chart
      (fun σ => A.arcs.leftExtension (1-σ))) (1-t) :=
    h.continuousAt (isOpen_Ioo.mem_nhds hz.1)
  have hr : ContinuousAt (fun q : ℝ => 1-q) t :=
    (continuous_const.sub continuous_id).continuousAt
  exact hc.comp hr

/-- The explicit actual coefficient varies continuously throughout its
physical near-one interval; no raw native-coordinate continuity is assumed. -/
theorem oneCornerDeterminantRatio_continuousAt
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    ContinuousAt (oneCornerDeterminantRatio E) t := by
  have ha := oneCornerVelocity_continuousAt E t ht hsmall
  have hb := canonicalSecondNormalReading_continuousAt E t ht hsmall
  have hd : Continuous (fun p : E2 × E2 => normalDet p.1 p.2) := by
    unfold normalDet
    fun_prop
  have hq : Continuous (normalQuarterTurn : E2 → E2) := by
    unfold normalQuarterTurn
    fun_prop
  exact (hd.continuousAt.comp (ha.prodMk hb)).div
    (hd.continuousAt.comp (ha.prodMk (hq.continuousAt.comp ha)))
    (normal_quarter_turn_det_pos (actual_one_corner_velocity_ne_zero E t ht hsmall)).ne'

theorem oneCornerDeterminantRatio_continuousOn
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ContinuousOn (oneCornerDeterminantRatio E)
      {t : ℝ | t ∈ Ioo (0:ℝ) 1 ∧ 1-t < E.edges.F.width/8} :=
  fun t ht => (oneCornerDeterminantRatio_continuousAt E t ht.1 ht.2).continuousWithinAt

/-- Exact sign relation with the ORIGINAL FORWARD arc reading. The source
reflection is responsible for the minus sign; positivity is not inferred. -/
theorem actual_one_corner_ratio_forward_sign
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    0 < oneCornerDeterminantRatio E t ↔
      normalDet
        (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
          (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1))
        (canonicalSecondNormalReading E t) < 0 := by
  have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.2,E.edges.F.width_pos]
  rw [actual_one_corner_forward_reading E.edges.F t htime]
  have hn : normalDet (-oneCornerVelocity E t) (canonicalSecondNormalReading E t) =
      -normalDet (oneCornerVelocity E t) (canonicalSecondNormalReading E t) := by
    simp only [normalDet,PiLp.neg_apply]
    ring
  change 0 < oneCornerDeterminantRatio E t ↔
    normalDet (-oneCornerVelocity E t) (canonicalSecondNormalReading E t) < 0
  rw [hn,neg_lt_zero]
  exact actual_one_corner_ratio_positive_iff E t ht hsmall

end Poincare4D.ActualOneCornerLowerCoefficient
#print axioms Poincare4D.ActualOneCornerLowerCoefficient.oneCornerDeterminantRatio_continuousOn
#print axioms Poincare4D.ActualOneCornerLowerCoefficient.actual_one_corner_ratio_forward_sign
