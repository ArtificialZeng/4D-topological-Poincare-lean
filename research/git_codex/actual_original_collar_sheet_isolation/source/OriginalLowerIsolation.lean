import OriginalEdgeIsolation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalCollarSheetIsolation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualTransverseSphereCornerChart PrescribedLocalCornerPatch
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {gammaL gammaR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR}

theorem original_zero_corner_sheet_eventually
    (W : OpenWholeCollar O T Q S a b E) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hsmall : t < E.edges.F.width/8) :
    ∀ᶠ z : Plane in 𝓝 (WholeWhitneyCollar.diam t),
      W.collar.map z ∈ range (normalSlice O T a) ↔ z.2 = 0 := by
  have hn := original_zero_normal_data E.edges.F
  have hsq : (t,0) ∈ openSquare E.edges.F.C₀.radius := by
    constructor <;> constructor <;> dsimp <;>
      linarith [ht.1,E.edges.F.width_zero,E.edges.F.C₀.width_le_radius,E.edges.F.C₀.radius_pos]
  have hc := actual_corner_sheet_eventually E.edges.F.C₀ hn.2.1 hn.1 hn.2.2 hsq
  have he : sourceCornerHomeoZero.symm (WholeWhitneyCollar.diam t) = (t,0) := by
    change (t-0/sourceScale t,0/sourceScale t) = (t,0)
    simp
  have hb := (sourceCornerHomeoZero.symm.continuous.tendsto (WholeWhitneyCollar.diam t))
  rw [he] at hb
  filter_upwards [hb.eventually hc,
    (corner_patches_open E.edges.F.width_small).1.mem_nhds (corner_edge_zero ht hsmall).1] with z hz hp
  rw [W.zero hp,Function.comp_apply,hz]
  change z.2/sourceScale z.1 = 0 ↔ z.2 = 0
  simp [div_eq_zero_iff,(sourceScale_pos z.1).ne']

theorem original_one_corner_sheet_eventually
    (W : OpenWholeCollar O T Q S a b E) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    ∀ᶠ z : Plane in 𝓝 (WholeWhitneyCollar.diam t),
      W.collar.map z ∈ range (normalSlice O T a) ↔ z.2 = 0 := by
  have hn := original_one_normal_data E.edges.F
  have hsq : (1-t,0) ∈ openSquare E.edges.F.C₁.radius := by
    constructor <;> constructor <;> dsimp <;>
      linarith [ht.2,E.edges.F.width_one,E.edges.F.C₁.width_le_radius,E.edges.F.C₁.radius_pos]
  have hc := actual_corner_sheet_eventually E.edges.F.C₁ hn.2.1 hn.1 hn.2.2 hsq
  have he : sourceCornerHomeoOne.symm (WholeWhitneyCollar.diam t) = (1-t,0) := by
    change (1-t-0/sourceScale (1-t),0/sourceScale (1-t)) = (1-t,0)
    simp
  have hb := (sourceCornerHomeoOne.symm.continuous.tendsto (WholeWhitneyCollar.diam t))
  rw [he] at hb
  filter_upwards [hb.eventually hc,
    (corner_patches_open E.edges.F.width_small).2.mem_nhds (corner_edge_one ht hsmall).1] with z hz hp
  rw [W.one hp,Function.comp_apply,hz]
  change z.2/sourceScale (1-z.1) = 0 ↔ z.2 = 0
  simp [div_eq_zero_iff,(sourceScale_pos (1-z.1)).ne']

/-- This includes BOTH original vertices and the entire closed lower edge. -/
theorem original_lower_sheet_eventually
    (W : OpenWholeCollar O T Q S a b E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z : Plane in 𝓝 (WholeWhitneyCollar.diam t),
      W.collar.map z ∈ range (normalSlice O T a) ↔ z.2 = 0 := by
  by_cases h0 : t < E.edges.F.width/8
  · exact original_zero_corner_sheet_eventually W ht h0
  by_cases h1 : 1-t < E.edges.F.width/8
  · exact original_one_corner_sheet_eventually W ht h1
  have hdom : (0,t) ∈ edgeRibbonDomain E.edges.width E.edges.F.width := by
    constructor <;> constructor <;> dsimp <;>
      linarith [E.edges.width_pos,E.edges.F.width_pos]
  have hc := original_edge_sheet_eventually E hdom
  have he : lowerRibbonSource.symm (WholeWhitneyCollar.diam t) = (0,t) := by
    change (0/edgeScale t,t) = (0,t); simp
  have hb := lowerRibbonSource.symm.continuous.tendsto (WholeWhitneyCollar.diam t)
  rw [he] at hb
  have hp : WholeWhitneyCollar.diam t ∈ lowerPatch E.edges.width E.edges.F.width :=
    (middle_edges_in_patches E.edges.width_pos E.edges.F.width_pos (le_of_not_gt h0) (le_of_not_gt h1)).1
  filter_upwards [hb.eventually hc,(edge_patches_open _ _).1.mem_nhds hp] with z hz hpatch
  rw [W.lower hpatch,Function.comp_apply,hz]
  change z.2/edgeScale z.1 = 0 ↔ z.2 = 0
  simp [div_eq_zero_iff,(edge_scale_pos z.1).ne']

end Poincare4D.ActualOriginalCollarSheetIsolation
