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

/-- The scalar positive cone is a genuine nonzero path in any real fibre. -/
theorem positive_cone_blend_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v w : V} (hv : v ≠ 0) {c : ℝ} (hc : 0 < c) (hw : w = c • v)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : (1-u) • v + u • w ≠ 0 := by
  have hp : 0 < 1-u+u*c := by
    rcases eq_or_lt_of_le hu.1 with he | hp
    · subst u; norm_num
    · exact add_pos_of_nonneg_of_pos (by linarith [hu.2]) (mul_pos hp hc)
  rw [hw,smul_smul,←add_smul]
  exact smul_ne_zero hp.ne' hv

/-- Both actual lower corner blends, with the SAME signed canonical field.
These are true quotient classes of W's native derivative, not a coordinate
substitute and not a successful-section premise. -/
theorem actual_two_lower_positive_blends (W : OpenWholeCollar O T Q S a b E)
    (h : EndpointCompatibility E) :
    ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioo 0 (endpointRoom E)) (u : ℝ) (_hu : u ∈ Icc (0:ℝ) 1),
        (1-u) • zeroCornerLowerClass W t (zero_time ht).1 (zero_time ht).2 +
          u • (ε • canonicalLowerClass W t (zero_time ht).1) ≠ 0) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioo (1-endpointRoom E) 1) (u : ℝ) (_hu : u ∈ Icc (0:ℝ) 1),
        (1-u) • oneCornerLowerClass W t (one_time ht).1 (one_time ht).2 +
          u • (ε • canonicalLowerClass W t (one_time ht).1) ≠ 0) := by
  obtain ⟨ε,hε,h0,h1⟩ := compatible_single_sign W h
  refine ⟨ε,hε,?_,?_⟩
  · intro t ht u hu
    have hq := actual_zero_ratio_comparison W ht
    apply positive_cone_blend_ne_zero
      (actual_whole_zero_lower_corner_class O T Q S a b A E W (zero_time ht).1 (zero_time ht).2)
      (h0 t ht) _ hu
    rw [hq.2,smul_smul]
    rfl
  · intro t ht u hu
    have hq := actual_one_ratio_comparison W ht
    apply positive_cone_blend_ne_zero
      (actual_one_corner_lower_class_ne_zero W t (one_time ht).1 (one_time ht).2)
      (h1 t ht) _ hu
    rw [hq.2,smul_smul]

end Poincare4D.ActualWholeWhitneyBoundarySection
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.actual_two_lower_positive_blends
