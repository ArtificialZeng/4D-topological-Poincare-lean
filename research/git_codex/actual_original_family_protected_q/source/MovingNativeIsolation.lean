import NativeSheetIsolation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalFamilyProtectedQ
open ActualOriginalCollarSheetIsolation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerImmersion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {a : NormalBall r} {gamma : ℝ → CellBoundary 3} {u v : E2}

variable {s : ℝ} {Q : Opens X}
  {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q} {b : NormalBall s}

/-- Original nonlinear corner coordinates have actual second-sheet preimage
equal to the first coordinate axis equation, near any point on its second edge. -/
theorem actual_corner_moving_sheet_eventually {p : X}
    {A B : ℝ → X} {src : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    (C : CornerPiece O T Q S a b p A B src)
    (hf : HasDerivAt (fun q => (C.chart.chart (A q)).2)
      (cornerUpperNormal O T Q S a b C) 0)
    (hf0 : (C.chart.chart (A 0)).2 = 0)
    (hn : cornerUpperNormal O T Q S a b C ≠ 0)
    {t : ℝ} (ht : (0,t) ∈ openSquare C.radius) :
    ∀ᶠ z : WholeWhitneyCollar.Plane in 𝓝 (0,t), C.map z ∈ range (normalSlice Q S b) ↔ z.1 = 0 := by
  have hb := (continuous_fst.tendsto (0,t)).eventually
    (normal_curve_zero_iff_eventually hf hf0 hn)
  filter_upwards [hb,(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ht] with z hz hsq
  rw [←ambientNormal_eq_iff_mem_slice Q S b (C.patch.image_tubes z hsq).2,
    (corner_patch_normal_coordinates O T Q S a b C hsq).2, add_eq_left]
  exact hz

/-- These are derivatives of the actual chart-composed original curves. -/
theorem actual_corner_upper_derivative {p : X}
    {A B : ℝ → X} {src : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    (C : CornerPiece O T Q S a b p A B src)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A) (hA0 : A 0 = p) :
    (C.chart.chart (A 0)).2 = 0 ∧
    HasDerivAt (fun q => (C.chart.chart (A q)).2)
      (cornerUpperNormal O T Q S a b C) 0 := by
  have h0 : (0:ℝ) ∈ Ioo (-2*C.radius) (2*C.radius) := by
    constructor <;> linarith [C.radius_pos]
  refine ⟨?_,?_⟩
  · rw [hA0,C.chart.center_eq]; rfl
  · exact (chart_curve_differentiableAt O T Q S a b C.chart A hA 0
      (C.patch.curves_source 0 h0).1).snd.hasFDerivAt.hasDerivAt

end Poincare4D.ActualOriginalFamilyProtectedQ
