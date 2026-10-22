import CornerUpperJoinBridge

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

theorem one_upper_corner_axis_mem
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (F : FourCornerJoins O T Q S a b A γL γR) {t : ℝ}
    (ht : 1-t ∈ Ioo (-F.width) F.width) : (0,1-t) ∈ openSquare F.C₁.radius := by
  have ht' := abs_lt.mpr ht
  have hb : |1-t| < F.C₁.radius := by
    linarith [F.width_one,F.C₁.width_le_radius,F.C₁.width_pos]
  constructor
  · constructor <;> linarith [F.C₁.radius_pos]
  · constructor <;> linarith [(abs_lt.mp hb).1,(abs_lt.mp hb).2,F.C₁.radius_pos]

/-- The mirrored endpoint keeps its TRUE reversed source curves and actual
one-upper join at (0,t); it is not silently reparametrized to the zero corner. -/
theorem original_one_upper_corner_blend
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (F : FourCornerJoins O T Q S a b A γL γR)
    {t : ℝ} (ht : 1-t ∈ Ioo (-F.width) F.width) (s : ℝ) :
    (Submodule.Quotient.mk
      ((1-s) • (tangentSpaceCast (𝓡∂ 4) (F.C₁.map (0,1-t))
        (joinExtension F.oneUpper (A.arcs.leftExtension 0) (0,t))
        (actualNormalVector O T Q S a b F.C₁.chart
          (fun σ => A.arcs.leftExtension (1-σ)) (fun σ => A.arcs.rightExtension (1-σ))
          F.C₁.map F.C₁.patch ⟨(0,1-t),one_upper_corner_axis_mem O T Q S a b A F ht⟩ 1)) +
       s • (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t))
        (joinExtension F.oneUpper (A.arcs.leftExtension 0) (0,t))
        (tubeCoordinateLift Q S b (γR t)
          (normalQuarterTurn (cornerUpperNormal O T Q S a b F.C₁))))) :
      TangentSpace (𝓡∂ 4) (joinExtension F.oneUpper (A.arcs.leftExtension 0) (0,t)) ⧸
        (mfderiv planeModel (𝓡∂ 4)
          (joinExtension F.oneUpper (A.arcs.leftExtension 0)) (0,t)).range) ≠ 0 := by
  let D := mfderiv planeModel (𝓡∂ 4)
    (joinExtension F.oneUpper (A.arcs.leftExtension 0)) (0,t)
  let N := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S)
    (joinExtension F.oneUpper (A.arcs.leftExtension 0) (0,t))
  let ν := cornerUpperNormal O T Q S a b F.C₁
  have hsL : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun σ => A.arcs.leftExtension (1-σ)) :=
    A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id)
  have hsR : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun σ => A.arcs.rightExtension (1-σ)) :=
    A.arcs.right_smooth.comp (contMDiff_const.sub contMDiff_id)
  have h0 : (0:ℝ) ∈ Ioo (-2*F.C₁.radius) (2*F.C₁.radius) := by
    constructor <;> linarith [F.C₁.radius_pos]
  have hf : HasDerivAt (fun σ => (F.C₁.chart.chart (A.arcs.leftExtension (1-σ))).2) ν 0 :=
    (chart_curve_differentiableAt O T Q S a b F.C₁.chart
      (fun σ => A.arcs.leftExtension (1-σ)) hsL 0
      (F.C₁.patch.curves_source 0 h0).1).snd.hasFDerivAt.hasDerivAt
  have hf0 : (F.C₁.chart.chart (A.arcs.leftExtension (1-0))).2 = 0 := by
    rw [sub_zero,A.left_one,F.C₁.chart.center_eq]; rfl
  have hν := (corner_normal_velocities_at_zero O T Q S a b F.C₁ hsL hsR
    (fun σ => A.left_sheet (1-σ)) (fun σ => A.right_sheet (1-σ))).2
  have hn := actual_join_normal_derivative_columns F.oneUpper (A.arcs.leftExtension 0) hf hf0 ht
  apply same_normal_reading_nonzero_blend D N ν hν hn.1 hn.2
  · dsimp [N]
    have htime : |1-t| ≤ F.C₁.radius := by
      have ht' := abs_lt.mpr ht
      linarith [F.width_one,F.C₁.width_le_radius,F.C₁.width_pos]
    have hedge : F.C₁.map (0,1-t) = A.arcs.rightExtension t := by
      simpa only [sub_sub_cancel] using F.C₁.patch.second_edge (1-t) htime
    have hbase : F.C₁.map (0,1-t) = joinExtension F.oneUpper (A.arcs.leftExtension 0) (0,t) :=
      hedge.trans ((F.right_arc t).symm.trans
        (join_extension_edge F.oneUpper (A.arcs.leftExtension 0) ht).symm)
    change (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S)
      (joinExtension F.oneUpper (A.arcs.leftExtension 0) (0,t)))
        (actualNormalVector O T Q S a b F.C₁.chart
          (fun σ => A.arcs.leftExtension (1-σ)) (fun σ => A.arcs.rightExtension (1-σ))
          F.C₁.map F.C₁.patch ⟨(0,1-t),one_upper_corner_axis_mem O T Q S a b A F ht⟩ 1) = _
    rw [←hbase]
    exact original_corner_upper_reading O T Q S a b F.C₁ _
  · dsimp [N]
    change (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S)
      (joinExtension F.oneUpper (A.arcs.leftExtension 0) (0,t)))
        (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn ν)) = _
    rw [join_extension_edge F.oneUpper (A.arcs.leftExtension 0) ht]
    exact tubeCoordinateLift_reading Q S b (γR t) (normalQuarterTurn ν)

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.original_one_upper_corner_blend
