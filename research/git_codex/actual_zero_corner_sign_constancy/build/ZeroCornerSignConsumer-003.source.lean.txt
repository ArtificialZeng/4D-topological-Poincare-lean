import ZeroCornerSignConstancy

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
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

/-- Exact frozen raw A/E/W consumer, with no supplier predicate input. -/
theorem exact_raw_zero_corner_sign_consumer :
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E),
    let η := min (1 : ℝ) (E.edges.F.width / 8)
    let D := actualLowerDeterminant O T Q S a b A E
    0 < η ∧ η / 2 ∈ Ioo (0 : ℝ) η ∧
    ContinuousOn D (Ioo (0 : ℝ) η) ∧
    (∀ t ∈ Ioo (0 : ℝ) η, D t ≠ 0) ∧
    ((∀ t ∈ Ioo (0 : ℝ) η, 0 < D t) ∨
     (∀ t ∈ Ioo (0 : ℝ) η, D t < 0)) :=
  zeroCornerSignConstancyTarget_holds O T Q S a b

/-- The literal expanded numerator consumer exposes the actual normal
projection derivative, canonical native lift, and same first arc. -/
theorem expanded_native_zero_corner_sign_consumer :
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E),
    let η := min (1 : ℝ) (E.edges.F.width / 8)
    let D := fun t : ℝ => normalDet
      (firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension t)
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
        (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t))
    0 < η ∧ η / 2 ∈ Ioo (0 : ℝ) η ∧
    ContinuousOn D (Ioo (0 : ℝ) η) ∧
    (∀ t ∈ Ioo (0 : ℝ) η, D t ≠ 0) ∧
    ((∀ t ∈ Ioo (0 : ℝ) η, 0 < D t) ∨
     (∀ t ∈ Ioo (0 : ℝ) η, D t < 0)) := by
  intro A γL γR E W
  exact zeroCornerSignConstancyTarget_holds O T Q S a b A γL γR E W

/-- Inside this same ZERO corner, the sign can be compared with the actual
specified midpoint. This makes no comparison with the ONE corner. -/
theorem actualLowerDeterminant_positive_iff_midpoint
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (min 1 (E.edges.F.width / 8))) :
    (0 < actualLowerDeterminant O T Q S a b A E t) ↔
      0 < actualLowerDeterminant O T Q S a b A E (min 1 (E.edges.F.width / 8) / 2) := by
  obtain ⟨hη,hmid,hcont,hne,hsign⟩ := zeroCornerSignConstancyTarget_holds O T Q S a b A γL γR E W
  rcases hsign with hp | hn
  · exact ⟨fun _ => hp _ hmid,fun _ => hp t ht⟩
  · constructor
    · intro h
      exact False.elim ((not_lt_of_ge (hn t ht).le) h)
    · intro h
      exact False.elim ((not_lt_of_ge (hn _ hmid).le) h)

end Poincare4D.ActualZeroCornerSignConstancy
#print axioms Poincare4D.ActualZeroCornerSignConstancy.exact_raw_zero_corner_sign_consumer
#print axioms Poincare4D.ActualZeroCornerSignConstancy.expanded_native_zero_corner_sign_consumer
#print axioms Poincare4D.ActualZeroCornerSignConstancy.actualLowerDeterminant_positive_iff_midpoint
