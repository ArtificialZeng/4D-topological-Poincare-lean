import MovingNativeIsolation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalFamilyProtectedQ
open ActualOriginalCollarSheetIsolation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualTransverseSphereCornerChart PrescribedLocalCornerPatch
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
abbrev Plane := WholeWhitneyCollar.Plane
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {gammaL gammaR : ℝ → CellBoundary 3}

theorem original_zero_upper_normal_data (F : FourCornerJoins O T Q S a b A gammaL gammaR) :
    (F.C₀.chart.chart (A.arcs.leftExtension 0)).2 = 0 ∧
    HasDerivAt (fun t => (F.C₀.chart.chart (A.arcs.leftExtension t)).2)
      (cornerUpperNormal O T Q S a b F.C₀) 0 ∧
    cornerUpperNormal O T Q S a b F.C₀ ≠ 0 := by
  have h := actual_corner_upper_derivative F.C₀ A.arcs.left_smooth
    A.left_zero
  exact ⟨h.1,h.2,(corner_normal_velocities_at_zero O T Q S a b F.C₀
    A.arcs.left_smooth A.arcs.right_smooth A.left_sheet A.right_sheet).2⟩

theorem original_one_upper_normal_data (F : FourCornerJoins O T Q S a b A gammaL gammaR) :
    (F.C₁.chart.chart (A.arcs.leftExtension (1-0))).2 = 0 ∧
    HasDerivAt (fun t => (F.C₁.chart.chart (A.arcs.leftExtension (1-t))).2)
      (cornerUpperNormal O T Q S a b F.C₁) 0 ∧
    cornerUpperNormal O T Q S a b F.C₁ ≠ 0 := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => 1-t) :=
    contMDiff_const.sub contMDiff_id
  have h := actual_corner_upper_derivative F.C₁ (A.arcs.left_smooth.comp hs)
    (by simpa using A.left_one)
  exact ⟨h.1,h.2,(corner_normal_velocities_at_zero O T Q S a b F.C₁
    (A.arcs.left_smooth.comp hs) (A.arcs.right_smooth.comp hs)
    (fun t => A.left_sheet (1-t)) (fun t => A.right_sheet (1-t))).2⟩

/-- The whole actual edge paste, with all three open pieces, has a genuine
local zero-set equation. -/
theorem original_edge_moving_sheet_eventually
    (E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR)
    {t : ℝ} (ht : (0,t) ∈ edgeRibbonDomain E.edges.width E.edges.F.width) :
    ∀ᶠ z : Plane in 𝓝 (0,t), E.edges.upper.map z ∈ range (normalSlice Q S b) ↔ z.1 = 0 := by
  have hz0 := original_zero_upper_normal_data E.edges.F
  have hz1 := original_one_upper_normal_data E.edges.F
  have hc : (0,t) ∈ (edgeRibbonDomain E.edges.width E.edges.F.width : Set Plane) := ht
  rw [edgeOpen_cover (δ:=E.edges.width) E.edges.F.width_pos] at hc
  rcases hc with (hc|hc)|hc
  · have hct : t < 3*E.edges.F.width/4 := hc.2
    have htl : E.edges.F.width/16 < t := hc.1.2.1
    have hj := actual_join_sheet_eventually E.edges.F.zeroUpper (A.arcs.leftExtension 0)
      hz0.2.1 hz0.1 hz0.2.2 (t:=t) (by
        change t ∈ Ioo (-E.edges.F.width) E.edges.F.width
        constructor <;> linarith [E.edges.F.width_pos])
    filter_upwards [hj,(edgeZeroOpen_isOpen _ _).mem_nhds hc] with z hz he
    rw [E.upper_open.zero he]; exact hz
  · have hp : (0,t) ∈ normalRibbonStrip E.edges.F.V.width := by
      exact ⟨⟨by linarith [E.edges.F.V.width_pos],E.edges.F.V.width_pos⟩,mem_univ _⟩
    filter_upwards [(normalRibbonStrip E.edges.F.V.width).isOpen.mem_nhds hp,
      (edgeMiddleOpen_isOpen _ _).mem_nhds hc] with z hz he
    rw [E.upper_open.middle he]
    exact actual_middle_sheet_iff E.edges.F.V (A.arcs.leftExtension 0) hz
  · have hct : 1-3*E.edges.F.width/4 < t := hc.2
    have htu : t < 1-E.edges.F.width/16 := hc.1.2.2
    have hj := actual_join_sheet_eventually E.edges.F.oneUpper (A.arcs.leftExtension 0)
      hz1.2.1 hz1.1 hz1.2.2 (t:=t) (by
        change 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width
        constructor <;> linarith [E.edges.F.width_pos])
    filter_upwards [hj,(edgeOneOpen_isOpen _ _).mem_nhds hc] with z hz he
    rw [E.upper_open.one he]; exact hz

end Poincare4D.ActualOriginalFamilyProtectedQ
