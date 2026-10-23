import MovingEdgeIsolation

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
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {gammaL gammaR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR}

theorem original_zero_corner_moving_eventually
    (W : OpenWholeCollar O T Q S a b E) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hsmall : t < E.edges.F.width/8) :
    ∀ᶠ z : Plane in 𝓝 (upper t),
      W.collar.map z ∈ range (normalSlice Q S b) ↔ z.2 = z.1*(1-z.1) := by
  have hn := original_zero_upper_normal_data E.edges.F
  have hsq : (0,t) ∈ openSquare E.edges.F.C₀.radius := by
    constructor <;> constructor <;> dsimp <;>
      linarith [ht.1,E.edges.F.width_zero,E.edges.F.C₀.width_le_radius,E.edges.F.C₀.radius_pos]
  have hc := actual_corner_moving_sheet_eventually E.edges.F.C₀ hn.2.1 hn.1 hn.2.2 hsq
  have hthalf : t < (1/2:ℝ) := by linarith [E.edges.F.width_small]
  have he : sourceCornerHomeoZero.symm (upper t) = (0,t) := by
    change (t-t*(1-t)/sourceScale t,t*(1-t)/sourceScale t) = (0,t)
    rw [show sourceScale t=1-t by exact max_eq_right (by linarith)]
    rw [mul_div_cancel_right₀ _ (by linarith : 1-t≠0)]
    simp
  have hb := sourceCornerHomeoZero.symm.continuous.tendsto (upper t)
  rw [he] at hb
  have halfmem : upper t ∈ {z : Plane | z.1 < (1/2:ℝ)} := hthalf
  filter_upwards [hb.eventually hc,
    (corner_patches_open E.edges.F.width_small).1.mem_nhds (corner_edge_zero ht hsmall).2,
    (isOpen_lt continuous_fst continuous_const).mem_nhds halfmem] with z hz hp hhalf
  rw [W.zero hp,Function.comp_apply,hz]
  change z.1-z.2/sourceScale z.1=0 ↔ z.2=z.1*(1-z.1)
  rw [show sourceScale z.1=1-z.1 by exact max_eq_right (by linarith)]
  have hnz : 1-z.1≠0 := by linarith
  rw [sub_eq_zero,eq_div_iff hnz]
  exact eq_comm

theorem original_one_corner_moving_eventually
    (W : OpenWholeCollar O T Q S a b E) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    ∀ᶠ z : Plane in 𝓝 (upper t),
      W.collar.map z ∈ range (normalSlice Q S b) ↔ z.2 = z.1*(1-z.1) := by
  have hn := original_one_upper_normal_data E.edges.F
  have hsq : (0,1-t) ∈ openSquare E.edges.F.C₁.radius := by
    constructor <;> constructor <;> dsimp <;>
      linarith [ht.2,E.edges.F.width_one,E.edges.F.C₁.width_le_radius,E.edges.F.C₁.radius_pos]
  have hc := actual_corner_moving_sheet_eventually E.edges.F.C₁ hn.2.1 hn.1 hn.2.2 hsq
  have hthalf : (1/2:ℝ) < t := by linarith [E.edges.F.width_small]
  have he : sourceCornerHomeoOne.symm (upper t) = (0,1-t) := by
    change (1-t-t*(1-t)/sourceScale (1-t),t*(1-t)/sourceScale (1-t)) = (0,1-t)
    rw [show sourceScale (1-t)=t by dsimp [sourceScale]; rw [sub_sub_cancel]; exact max_eq_right (le_of_lt hthalf)]
    rw [mul_div_cancel_left₀ _ (by linarith : t≠0)]
    simp
  have hb := sourceCornerHomeoOne.symm.continuous.tendsto (upper t)
  rw [he] at hb
  have halfmem : upper t ∈ {z : Plane | (1/2:ℝ) < z.1} := hthalf
  filter_upwards [hb.eventually hc,
    (corner_patches_open E.edges.F.width_small).2.mem_nhds (corner_edge_one ht hsmall).2,
    (isOpen_lt continuous_const continuous_fst).mem_nhds halfmem] with z hz hp hhalf
  rw [W.one hp,Function.comp_apply,hz]
  change 1-z.1-z.2/sourceScale (1-z.1)=0 ↔ z.2=z.1*(1-z.1)
  rw [show sourceScale (1-z.1)=z.1 by dsimp [sourceScale]; rw [sub_sub_cancel]; exact max_eq_right (le_of_lt hhalf)]
  have hnz : z.1≠0 := by linarith
  rw [sub_eq_zero,eq_div_iff hnz,mul_comm]
  exact eq_comm

/-- Both original vertices and the entire closed upper edge are included. -/
theorem original_upper_moving_sheet_eventually
    (W : OpenWholeCollar O T Q S a b E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z : Plane in 𝓝 (upper t),
      W.collar.map z ∈ range (normalSlice Q S b) ↔ z.2 = z.1*(1-z.1) := by
  by_cases h0 : t < E.edges.F.width/8
  · exact original_zero_corner_moving_eventually W ht h0
  by_cases h1 : 1-t < E.edges.F.width/8
  · exact original_one_corner_moving_eventually W ht h1
  have hdom : (0,t) ∈ edgeRibbonDomain E.edges.width E.edges.F.width := by
    constructor <;> constructor <;> dsimp <;>
      linarith [E.edges.width_pos,E.edges.F.width_pos]
  have hc := original_edge_moving_sheet_eventually E hdom
  have he : upperRibbonSource.symm (upper t) = (0,t) := by
    change ((t*(1-t)-t*(1-t))/edgeScale t,t) = (0,t); simp
  have hb := upperRibbonSource.symm.continuous.tendsto (upper t)
  rw [he] at hb
  have hp : upper t ∈ upperPatch E.edges.width E.edges.F.width :=
    (middle_edges_in_patches E.edges.width_pos E.edges.F.width_pos (le_of_not_gt h0) (le_of_not_gt h1)).2
  filter_upwards [hb.eventually hc,(edge_patches_open _ _).2.mem_nhds hp] with z hz hpatch
  rw [W.upper hpatch,Function.comp_apply,hz]
  change (z.1*(1-z.1)-z.2)/edgeScale z.1 = 0 ↔ z.2 = z.1*(1-z.1)
  rw [div_eq_zero_iff]
  simp only [(edge_scale_pos z.1).ne',or_false,sub_eq_zero]
  exact eq_comm

end Poincare4D.ActualOriginalFamilyProtectedQ
