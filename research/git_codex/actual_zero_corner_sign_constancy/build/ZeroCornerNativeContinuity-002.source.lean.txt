import ZeroCornerSignTarget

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

/-- Read the canonical actual sphere normal through the SECOND original tube.
Continuity comes from native tangent maps and the literal SAME basepoint. -/
theorem actual_second_normal_lower_reading_continuousOn
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ContinuousOn (fun t : ℝ =>
      mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
        (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t))
      (Ioo (0 : ℝ) (min 1 (E.edges.F.width / 8))) := by
  have hγ := actual_ribbon_curve_smooth E.edges.F.P
  have hν := (CanonicalSphereArcNormal.canonicalNativeNormal_smooth γL hγ).continuous
  let sec : ℝ → TangentBundle (𝓡∂ 4) X := fun t =>
    ⟨normalSlice O T a (γL t),
      lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t⟩
  have hsec : Continuous sec := actual_lower_native_lift_continuous O T a γL _ hν
  have hfixed : Continuous (fun v : TangentBundle 𝓘(ℝ,E2) E2 =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E2) v).2) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E2)).continuous
  intro t ht
  have ht0 : 0 < t := ht.1
  have ht8 : t < E.edges.F.width / 8 := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [E.edges.F.width_pos]
  have haxis := zero_lower_corner_axis_mem O T Q S a b A E.edges.F htime
  have hsrc := (E.edges.F.C₀.patch.curves_source t haxis.1).1
  have hQ : normalSlice O T a (γL t) ∈ Q := by
    rw [E.edges.F.left_arc t]
    exact (E.edges.F.C₀.chart.source_subset hsrc).2
  have htan : ContinuousAt (tangentMap (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S)) (sec t) :=
    (ambientNormal_smoothAt Q S hQ).continuousAt_tangentMap (by simp)
  have hh := hfixed.continuousAt.comp (htan.comp (f := sec) hsec.continuousAt)
  change ContinuousAt (fun u : ℝ =>
    mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a (γL u))
      (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) u)) t at hh
  have heq : (fun u : ℝ =>
      mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a (γL u))
        (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) u)) =
      (fun u : ℝ =>
      mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension u)
        (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) u)) := by
    funext u
    rw [E.edges.F.left_arc u]
  rw [heq] at hh
  exact hh.continuousWithinAt

/-- The literal determinant numerator varies continuously on the inhabited
positive ZERO-corner room. No fixed ambient tangent-coordinate continuity is used. -/
theorem actualLowerDeterminant_continuousOn
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ContinuousOn (actualLowerDeterminant O T Q S a b A E)
      (Ioo (0 : ℝ) (min 1 (E.edges.F.width / 8))) := by
  have hav : ContinuousOn
      (firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension)
      (Ioo (0 : ℝ) (min 1 (E.edges.F.width / 8))) :=
    firstCoordinateVelocity_continuousOn O T Q S a b E.edges.F.C₀.chart
      A.arcs.leftExtension A.arcs.left_smooth isOpen_Ioo (by
        intro t ht
        have ht8 : t < E.edges.F.width / 8 := lt_of_lt_of_le ht.2 (min_le_right _ _)
        have htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
          constructor <;> linarith [ht.1,E.edges.F.width_pos]
        exact (E.edges.F.C₀.patch.curves_source t
          (zero_lower_corner_axis_mem O T Q S a b A E.edges.F htime).1).1)
  have hn := actual_second_normal_lower_reading_continuousOn O T Q S a b A E
  have hdet : Continuous (fun z : E2 × E2 => normalDet z.1 z.2) := by
    simp only [normalDet]
    fun_prop
  exact hdet.comp_continuousOn (hav.prodMk hn)


end Poincare4D.ActualZeroCornerSignConstancy
#print axioms Poincare4D.ActualZeroCornerSignConstancy.actual_second_normal_lower_reading_continuousOn
#print axioms Poincare4D.ActualZeroCornerSignConstancy.actualLowerDeterminant_continuousOn
