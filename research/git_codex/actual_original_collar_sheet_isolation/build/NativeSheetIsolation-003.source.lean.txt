import NormalBlendIsolation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalCollarSheetIsolation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerImmersion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {a : NormalBall r} {gamma : ℝ → CellBoundary 3} {u v : E2}

theorem actual_middle_sheet_iff
    (P : IntervalBridgeRibbon O T a gamma u v) (d : X)
    {z : WholeWhitneyCollar.Plane} (hz : z ∈ normalRibbonStrip P.width) :
    extendOpen (normalRibbonStrip P.width) (fun q => (P.map q).val) d z ∈
      range (normalSlice O T a) ↔ z.1 = 0 := by
  rw [extend_open_apply (normalRibbonStrip P.width) (fun q => (P.map q).val) d ⟨z,hz⟩]
  rw [←ambientNormal_eq_iff_mem_slice O T a (P.map ⟨z,hz⟩).property]
  rw [ambientNormal_apply, P.normal_eq]
  simpa only [add_eq_left, smul_eq_zero, or_iff_left (P.normal_ne_zero z.2)]

/-- Full actual join map has exactly its zero normal axis as sheet preimage
on an OPEN neighborhood of each local edge point. -/
theorem actual_join_sheet_eventually
    {last : Bool} {eta : ℝ} {P : IntervalBridgeRibbon O T a gamma u v}
    {hw : eta ≤ P.width} {K : WholeWhitneyCollar.Plane → X} {params : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    {f : ℝ → E2} {nu : E2}
    (J : ActualTubeJoin last eta O T a gamma P hw K params f nu) (d : X)
    (hf : HasDerivAt f nu 0) (hf0 : f 0 = 0) (hn : nu ≠ 0)
    {t : ℝ} (ht : cornerTime last t ∈ Ioo (-eta) eta) :
    ∀ᶠ z : WholeWhitneyCollar.Plane in 𝓝 (0,t), joinExtension J d z ∈ range (normalSlice O T a) ↔ z.1 = 0 := by
  have hb := (continuous_fst.tendsto (0,t)).eventually
    (normal_blend_zero_iff_eventually hf hf0 hn)
  filter_upwards [hb,(joinOpen J).isOpen.mem_nhds (join_axis_in J ht)] with z hz hj
  obtain ⟨q,hq,hqz⟩ := hj
  let w : J.domain := ⟨q,hq⟩
  have hwz : w.val.val = z := hqz
  have he : joinExtension J d z = (J.map w).val := by
    rw [←hwz]; exact join_extension_apply J d w
  rw [he, ←ambientNormal_eq_iff_mem_slice O T a (J.map w).property,
    ambientNormal_apply, J.normal, hwz, add_assoc, add_eq_left]
  exact hz (joinCoefficient last eta z)
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

variable {s : ℝ} {Q : Opens X}
  {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q} {b : NormalBall s}

/-- Original nonlinear corner coordinates have actual first-sheet preimage
equal to the second coordinate axis equation, near any point on its first edge. -/
theorem actual_corner_sheet_eventually {p : X}
    {A B : ℝ → X} {src : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    (C : CornerPiece O T Q S a b p A B src)
    (hf : HasDerivAt (fun q => (C.chart.chart (B q)).1)
      (cornerLowerNormal O T Q S a b C) 0)
    (hf0 : (C.chart.chart (B 0)).1 = 0)
    (hn : cornerLowerNormal O T Q S a b C ≠ 0)
    {t : ℝ} (ht : (t,0) ∈ openSquare C.radius) :
    ∀ᶠ z : WholeWhitneyCollar.Plane in 𝓝 (t,0), C.map z ∈ range (normalSlice O T a) ↔ z.2 = 0 := by
  have hb := (continuous_snd.tendsto (t,0)).eventually
    (normal_curve_zero_iff_eventually hf hf0 hn)
  filter_upwards [hb,(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ht] with z hz hsq
  rw [←ambientNormal_eq_iff_mem_slice O T a (C.patch.image_tubes z hsq).1,
    (corner_patch_normal_coordinates O T Q S a b C hsq).1, add_eq_left]
  exact hz

/-- These are derivatives of the actual chart-composed original curves. -/
theorem actual_corner_lower_derivative {p : X}
    {A B : ℝ → X} {src : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    (C : CornerPiece O T Q S a b p A B src)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B) (hB0 : B 0 = p) :
    (C.chart.chart (B 0)).1 = 0 ∧
    HasDerivAt (fun q => (C.chart.chart (B q)).1)
      (cornerLowerNormal O T Q S a b C) 0 := by
  have h0 : (0:ℝ) ∈ Ioo (-2*C.radius) (2*C.radius) := by
    constructor <;> linarith [C.radius_pos]
  refine ⟨?_,?_⟩
  · rw [hB0,C.chart.center_eq]; rfl
  · exact (chart_curve_differentiableAt O T Q S a b C.chart B hB 0
      (C.patch.curves_source 0 h0).2).fst.hasFDerivAt.hasDerivAt

end Poincare4D.ActualOriginalCollarSheetIsolation
