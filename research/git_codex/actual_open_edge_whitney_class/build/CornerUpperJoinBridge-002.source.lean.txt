import MiddleRibbonSheetLine
import ActualCornerNormalReading

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOpenEdgeWhitney
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerImmersion
open PrescribedCornerNormalFrame
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

theorem quarter_turn_identification (ν : E2) :
    Poincare4D.MixedCornerFrame.quarterTurn ν = normalQuarterTurn ν := by
  ext i
  fin_cases i <;> simp [normalQuarterTurn]

/-- The ACTUAL old corner column 1 has the original SECOND normal reading
along its entire upper edge; no chosen free frame is substituted for it. -/
theorem original_corner_upper_reading {p : X} {A B : ℝ → X}
    {src : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    (C : CornerPiece O T Q S a b p A B src) {t : ℝ}
    (hz : (0,t) ∈ openSquare C.radius) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (C.map (0,t))
      (actualNormalVector O T Q S a b C.chart A B C.map C.patch ⟨(0,t),hz⟩ 1) =
        normalQuarterTurn (cornerUpperNormal O T Q S a b C) := by
  exact (actual_corner_whitney_normal_reading O T Q S a b C.chart A B
    C.map C.patch ⟨(0,t),hz⟩).trans (quarter_turn_identification _)

/-- Source membership is derived from the actual old widths. -/
theorem zero_upper_corner_axis_mem
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (F : FourCornerJoins O T Q S a b A γL γR) {t : ℝ}
    (ht : t ∈ Ioo (-F.width) F.width) : (0,t) ∈ openSquare F.C₀.radius := by
  have ht' := abs_lt.mpr ht
  have hb : |t| < F.C₀.radius := by
    linarith [F.width_zero,F.C₀.width_le_radius,F.C₀.width_pos]
  constructor
  · constructor <;> linarith [F.C₀.radius_pos]
  · constructor <;> linarith [(abs_lt.mp hb).1,(abs_lt.mp hb).2,F.C₀.radius_pos]

/-- Across the TRUE zero-upper join, the original corner column 1 and
explicit original-tube representative are connected by nonzero native
quotient classes. Base casts below connect PROVABLY EQUAL physical points. -/
theorem original_zero_upper_corner_blend
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (F : FourCornerJoins O T Q S a b A γL γR)
    {t : ℝ} (ht : t ∈ Ioo (-F.width) F.width) (s : ℝ) :
    (Submodule.Quotient.mk
      ((1-s) • (tangentSpaceCast (𝓡∂ 4) (F.C₀.map (0,t))
        (joinExtension F.zeroUpper (A.arcs.leftExtension 0) (0,t))
        (actualNormalVector O T Q S a b F.C₀.chart
          A.arcs.leftExtension A.arcs.rightExtension F.C₀.map F.C₀.patch
            ⟨(0,t),zero_upper_corner_axis_mem O T Q S a b A F ht⟩ 1)) +
       s • (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t))
        (joinExtension F.zeroUpper (A.arcs.leftExtension 0) (0,t))
        (tubeCoordinateLift Q S b (γR t)
          (normalQuarterTurn (cornerUpperNormal O T Q S a b F.C₀))))) :
      TangentSpace (𝓡∂ 4) (joinExtension F.zeroUpper (A.arcs.leftExtension 0) (0,t)) ⧸
        (mfderiv planeModel (𝓡∂ 4)
          (joinExtension F.zeroUpper (A.arcs.leftExtension 0)) (0,t)).range) ≠ 0 := by
  let D := mfderiv planeModel (𝓡∂ 4)
    (joinExtension F.zeroUpper (A.arcs.leftExtension 0)) (0,t)
  let N := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S)
    (joinExtension F.zeroUpper (A.arcs.leftExtension 0) (0,t))
  let ν := cornerUpperNormal O T Q S a b F.C₀
  have h0 : (0:ℝ) ∈ Ioo (-2*F.C₀.radius) (2*F.C₀.radius) := by
    constructor <;> linarith [F.C₀.radius_pos]
  have hf : HasDerivAt (fun σ => (F.C₀.chart.chart (A.arcs.leftExtension σ)).2) ν 0 :=
    (chart_curve_differentiableAt O T Q S a b F.C₀.chart A.arcs.leftExtension
      A.arcs.left_smooth 0 (F.C₀.patch.curves_source 0 h0).1).snd.hasFDerivAt.hasDerivAt
  have hf0 : (F.C₀.chart.chart (A.arcs.leftExtension 0)).2 = 0 := by
    rw [A.left_zero,F.C₀.chart.center_eq]; rfl
  have hν := (corner_normal_velocities_at_zero O T Q S a b F.C₀
    A.arcs.left_smooth A.arcs.right_smooth A.left_sheet A.right_sheet).2
  have hn := actual_join_normal_derivative_columns F.zeroUpper (A.arcs.leftExtension 0) hf hf0 ht
  apply same_normal_reading_nonzero_blend D N ν hν hn.1 hn.2
  · dsimp [N]
    have htime : |t| ≤ F.C₀.radius := by
      have ht' := abs_lt.mpr ht
      linarith [F.width_zero,F.C₀.width_le_radius,F.C₀.width_pos]
    have hbase : F.C₀.map (0,t) = joinExtension F.zeroUpper (A.arcs.leftExtension 0) (0,t) := by
      exact (F.C₀.patch.second_edge t htime).trans
        ((F.right_arc t).symm.trans (join_extension_edge F.zeroUpper (A.arcs.leftExtension 0) ht).symm)
    change (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S)
      (joinExtension F.zeroUpper (A.arcs.leftExtension 0) (0,t)))
        (actualNormalVector O T Q S a b F.C₀.chart
          A.arcs.leftExtension A.arcs.rightExtension F.C₀.map F.C₀.patch
            ⟨(0,t),zero_upper_corner_axis_mem O T Q S a b A F ht⟩ 1) = _
    rw [←hbase]
    exact original_corner_upper_reading O T Q S a b F.C₀ _
  · dsimp [N]
    change (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S)
      (joinExtension F.zeroUpper (A.arcs.leftExtension 0) (0,t)))
        (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn ν)) = _
    rw [join_extension_edge F.zeroUpper (A.arcs.leftExtension 0) ht]
    exact tubeCoordinateLift_reading Q S b (γR t) (normalQuarterTurn ν)

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.original_zero_upper_corner_blend
