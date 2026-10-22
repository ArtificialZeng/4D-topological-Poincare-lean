import OneCornerLowerFinal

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
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

def canonicalSecondNormalReading (_E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) : E2 :=
  mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
    (tangentSpaceCast (𝓡∂ 4) (normalSlice O T a (γL t)) (A.arcs.leftExtension t)
      (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t))

/-- Explicit coefficient, not chosen from a desired successful comparison. -/
def oneCornerDeterminantRatio (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) : ℝ :=
  normalDet (oneCornerVelocity E t) (canonicalSecondNormalReading E t) /
    normalDet (oneCornerVelocity E t) (normalQuarterTurn (oneCornerVelocity E t))

private theorem det_of_tangent_difference (av w : E2) (c k : ℝ)
    (h : k • (-av) = w - c • normalQuarterTurn av) :
    normalDet av w = c * normalDet av (normalQuarterTurn av) := by
  have he := congrArg (normalDet av) h
  have hz : normalDet av (k • (-av)) = 0 := by
    simp only [normalDet,PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul]
    ring
  have hs : normalDet av (w - c • normalQuarterTurn av) =
      normalDet av w - c * normalDet av (normalQuarterTurn av) := by
    simp only [normalDet,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [hz,hs] at he
  linarith

/-- Every actual quotient comparison has this determinant ratio. The
quotient difference is first proved to lie in the actual disk-sheet line. -/
theorem actual_one_corner_coefficient_formula (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8)
    {c : ℝ} (hc : canonicalLowerClass W t ht = c • oneCornerLowerClass W t ht hsmall) :
    c = oneCornerDeterminantRatio E t := by
  let w : VFour := lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t
  let v := oneCornerVector E t ht hsmall
  let D : WholeWhitneyCollar.Plane →L[ℝ] VFour := mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)
  let N : VFour →L[ℝ] E2 := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
  have hdisk : w - c • v ∈ D.range := by
    apply (Submodule.Quotient.mk_eq_zero D.range).mp
    change D.range.mkQ (w - c • v) = 0
    rw [map_sub,map_smul]
    change canonicalLowerClass W t ht - c • oneCornerLowerClass W t ht hsmall = 0
    exact sub_eq_zero.mpr hc
  have hwS : w ∈ originalSheetTangent O T a (γL t) :=
    ⟨CanonicalSphereArcNormal.canonicalNativeNormal γL t,rfl⟩
  have hdata := actual_one_corner_vector_readings W t ht hsmall
  have hsheet : w - c • v ∈ originalSheetTangent O T a (γL t) :=
    (originalSheetTangent O T a (γL t)).sub_mem hwS
      ((originalSheetTangent O T a (γL t)).smul_mem c hdata.1)
  have hG := actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W
  have hline := (actual_whole_open_edge_lines_of_germs W hG ht).1.1
  have hin : w - c • v ∈ ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) := by
    rw [←hline]
    exact ⟨hdisk,hsheet⟩
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hin
  have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.2,E.edges.F.width_pos]
  have hread := actual_one_corner_forward_reading E.edges.F t htime
  have he := congrArg N hk
  change N (k • (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1)) = N (w - c • v) at he
  rw [map_smul,map_sub,map_smul] at he
  have hread' : N (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) =
      -oneCornerVelocity E t := hread
  have hsecond' : N v = normalQuarterTurn (oneCornerVelocity E t) := hdata.2
  rw [hread',hsecond'] at he
  change k • (-oneCornerVelocity E t) =
    canonicalSecondNormalReading E t - c • normalQuarterTurn (oneCornerVelocity E t) at he
  have hd := det_of_tangent_difference (oneCornerVelocity E t) (canonicalSecondNormalReading E t) c k he
  have hp := normal_quarter_turn_det_pos (actual_one_corner_velocity_ne_zero E t ht hsmall)
  exact (eq_div_iff hp.ne').mpr hd.symm

/-- A fully explicit, nonzero producer for the SAME unique coefficient. -/
theorem actual_one_corner_determinant_ratio_comparison (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    oneCornerDeterminantRatio E t ≠ 0 ∧
      canonicalLowerClass W t ht = oneCornerDeterminantRatio E t • oneCornerLowerClass W t ht hsmall := by
  obtain ⟨c,hc,_⟩ := actual_one_corner_lower_coefficient W t ht hsmall
  have he := actual_one_corner_coefficient_formula W t ht hsmall hc.2
  exact he ▸ hc

/-- Rank supplies a positive denominator, not a sign for the coefficient. -/
theorem actual_one_corner_ratio_positive_iff (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    0 < oneCornerDeterminantRatio E t ↔
      0 < normalDet (oneCornerVelocity E t) (canonicalSecondNormalReading E t) := by
  exact div_pos_iff_of_pos_right
    (normal_quarter_turn_det_pos (actual_one_corner_velocity_ne_zero E t ht hsmall))

end Poincare4D.ActualOneCornerLowerCoefficient
#print axioms Poincare4D.ActualOneCornerLowerCoefficient.actual_one_corner_determinant_ratio_comparison
