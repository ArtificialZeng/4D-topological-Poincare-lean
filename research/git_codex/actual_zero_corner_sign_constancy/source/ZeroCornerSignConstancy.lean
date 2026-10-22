import ZeroCornerNativeContinuity
import ZeroCornerDeterminant

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualZeroCornerSignConstancy
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- A continuous nonzero real function on a connected domain has one actual
sign. The inhabited point prevents a vacuous orientation certificate. -/
theorem preconnected_nonzero_uniform_sign {Y : Type*} [TopologicalSpace Y]
    {U : Set Y} (hU : IsPreconnected U) (f : Y → ℝ)
    (hf : ContinuousOn f U) (hn : ∀ t ∈ U, f t ≠ 0)
    (c : Y) (hc : c ∈ U) :
    (∀ t ∈ U, 0 < f t) ∨ (∀ t ∈ U, f t < 0) := by
  rcases (hn c hc).lt_or_gt with hneg | hpos
  · right
    intro t ht
    by_contra h
    have hnonneg : 0 ≤ f t := le_of_not_gt h
    obtain ⟨u, hu, hu0⟩ := hU.intermediate_value hc ht hf ⟨hneg.le, hnonneg⟩
    exact hn u hu hu0
  · left
    intro t ht
    by_contra h
    have hnonpos : f t ≤ 0 := le_of_not_gt h
    obtain ⟨u, hu, hu0⟩ := hU.intermediate_value ht hc hf ⟨hnonpos, hpos.le⟩
    exact hn u hu hu0

/-- The actual nonzero original lower coefficient and its proved literal ratio
force the actual determinant numerator to be nonzero. -/
theorem actualLowerDeterminant_ne_zero_of_reading
    (hreading : zeroCornerDeterminantTarget O T Q S a b)
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (min 1 (E.edges.F.width / 8))) :
    actualLowerDeterminant O T Q S a b A E t ≠ 0 := by
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have ht8 : t < E.edges.F.width / 8 := lt_of_lt_of_le ht.2 (min_le_right _ _)
  obtain ⟨hden,c,hc,hunique⟩ := hreading A γL γR E W t ht1 ht8
  intro hz
  apply hc.1
  rw [hc.2.2.1,hz,zero_div]

/-- This assembly uses the genuine native continuity proved above, the
original determinant ratio, and the connected positive room. -/
theorem zeroCornerSignConstancy_of_determinant_reading
    (hreading : zeroCornerDeterminantTarget O T Q S a b) :
    zeroCornerSignConstancyTarget O T Q S a b := by
  intro A γL γR E W
  dsimp only
  have hη : 0 < min (1 : ℝ) (E.edges.F.width / 8) :=
    lt_min zero_lt_one (div_pos E.edges.F.width_pos (by norm_num))
  have hc : min (1 : ℝ) (E.edges.F.width / 8) / 2 ∈
      Ioo (0 : ℝ) (min 1 (E.edges.F.width / 8)) := by
    constructor <;> linarith
  have hcont := actualLowerDeterminant_continuousOn O T Q S a b A E
  have hn : ∀ t ∈ Ioo (0 : ℝ) (min 1 (E.edges.F.width / 8)),
      actualLowerDeterminant O T Q S a b A E t ≠ 0 := by
    intro t ht
    exact actualLowerDeterminant_ne_zero_of_reading O T Q S a b hreading A E W ht
  exact ⟨hη,hc,hcont,hn,
    preconnected_nonzero_uniform_sign isPreconnected_Ioo
      (actualLowerDeterminant O T Q S a b A E) hcont hn _ hc⟩

/-- The exact frozen raw target, now consuming the internally proved original
ZERO-corner coefficient determinant formula, with no new certificate input. -/
theorem zeroCornerSignConstancyTarget_holds :
    zeroCornerSignConstancyTarget O T Q S a b :=
  zeroCornerSignConstancy_of_determinant_reading O T Q S a b
    (zeroCornerDeterminantTarget_holds O T Q S a b)

end Poincare4D.ActualZeroCornerSignConstancy
#print axioms Poincare4D.ActualZeroCornerSignConstancy.preconnected_nonzero_uniform_sign
#print axioms Poincare4D.ActualZeroCornerSignConstancy.actualLowerDeterminant_ne_zero_of_reading
#print axioms Poincare4D.ActualZeroCornerSignConstancy.zeroCornerSignConstancy_of_determinant_reading
#print axioms Poincare4D.ActualZeroCornerSignConstancy.zeroCornerSignConstancyTarget_holds
