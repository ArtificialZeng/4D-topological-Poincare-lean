import OriginalMovingCleanColumnsTarget
import ClosedStationaryLineCore
import LensExchangeCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalMovingCleanColumns
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData ActualNativeRoundPositionProducer
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerImmersion ActualOpenEdgeWhitney
open ActualOriginalCollarSheetIsolation ActualClosedStationarySheetLine
open ActualLensEdgeExchange ActualOriginalMovingSourceChart
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- The actual upper normal is the derivative of the second coordinate of
its original first corner curve. -/
theorem actual_corner_upper_derivative {p : X} {f g : ℝ → X}
    {src : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    (C : CornerPiece O T Q S a b p f g src)
    (hf : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ f) :
    HasDerivAt (fun q => (C.chart.chart (f q)).2)
      (cornerUpperNormal O T Q S a b C) 0 := by
  have h0 : (0:ℝ) ∈ Ioo (-2*C.radius) (2*C.radius) := by
    constructor <;> linarith [C.radius_pos]
  exact (chart_curve_differentiableAt O T Q S a b C.chart f hf 0
    (C.patch.curves_source 0 h0).1).snd.hasFDerivAt.hasDerivAt

theorem original_zero_upper_normal_data
    (F : FourCornerJoins O T Q S a b A γL γR) :
    HasDerivAt (fun q => (F.C₀.chart.chart (A.arcs.leftExtension q)).2)
      (cornerUpperNormal O T Q S a b F.C₀) 0 ∧
    cornerUpperNormal O T Q S a b F.C₀ ≠ 0 := by
  exact ⟨actual_corner_upper_derivative F.C₀ A.arcs.left_smooth,
    (corner_normal_velocities_at_zero O T Q S a b F.C₀
      A.arcs.left_smooth A.arcs.right_smooth A.left_sheet A.right_sheet).2⟩

theorem original_one_upper_normal_data
    (F : FourCornerJoins O T Q S a b A γL γR) :
    HasDerivAt (fun q => (F.C₁.chart.chart (A.arcs.leftExtension (1-q))).2)
      (cornerUpperNormal O T Q S a b F.C₁) 0 ∧
    cornerUpperNormal O T Q S a b F.C₁ ≠ 0 := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun q : ℝ => 1-q) :=
    contMDiff_const.sub contMDiff_id
  exact ⟨actual_corner_upper_derivative F.C₁ (A.arcs.left_smooth.comp hs),
    (corner_normal_velocities_at_zero O T Q S a b F.C₁
      (A.arcs.left_smooth.comp hs) (A.arcs.right_smooth.comp hs)
      (fun q => A.left_sheet (1-q)) (fun q => A.right_sheet (1-q))).2⟩

variable (W : OpenWholeCollar O T Q S a b E)

omit [T2Space X] in
/-- The full original right open edge gives the horizontal germ after the
already proved polynomial edge exchange. -/
theorem exchanged_right_arc_germ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (fun q : ℝ => (W.collar.map ∘ sigma) (q,0)) =ᶠ[𝓝 t] A.arcs.rightExtension := by
  obtain ⟨η,hη,hcoll⟩ := collar_right_expanded W.collar
  have hm : t ∈ Ioo (-η) (1+η) := by constructor <;> linarith [ht.1,ht.2]
  filter_upwards [isOpen_Ioo.mem_nhds hm] with q hq
  change W.collar.map (sigma (diam q)) = A.arcs.rightExtension q
  rw [sigma_diam]
  exact hcoll q hq

theorem exchanged_collar_smooth (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ContMDiffAt planeModel JFour ∞ (W.collar.map ∘ sigma) (t,0) := by
  have hw := (actual_whole_edges_smooth W ht).2
  have he : sigma (t,0) = upper t := sigma_diam t
  rw [←he] at hw
  exact hw.comp (t,0) contDiff_sigma.contMDiff.contMDiffAt

/-- Edge exchange is an actual derivative equivalence, so it retains the
literal native tangent range on the original upper edge. -/
theorem exchanged_collar_range (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (mfderiv planeModel JFour (W.collar.map ∘ sigma) (t,0)).range =
      (mfderiv planeModel JFour W.collar.map (upper t)).range := by
  have he : sigma (t,0) = upper t := sigma_diam t
  have hw := (actual_whole_edges_smooth W ht).2
  have hw' : MDifferentiableAt planeModel JFour W.collar.map (sigma (t,0)) := by
    rw [he]
    exact hw.mdifferentiableAt (by simp)
  have hd := mfderiv_comp (t,0) hw'
    (contDiff_sigma.contMDiff.mdifferentiableAt (by simp))
  rw [he] at hd
  rw [hd]
  have hl := edgeExchangeDiffeomorph.toPartialDiffeomorph.isLocalDiffeomorphAt
    planeModel planeModel ∞ (show (t,0) ∈ (Set.univ : Set WholeWhitneyCollar.Plane) from mem_univ _)
  apply SetLike.coe_injective
  exact (hl.mfderivToContinuousLinearEquiv (by simp)).surjective.range_comp _

theorem zero_exchanged_vertical_normal_derivative :
    HasDerivAt (fun q : ℝ => ambientNormal Q S (W.collar.map (0,-q)))
      (cornerUpperNormal O T Q S a b E.edges.F.C₀) 0 := by
  have hp : diam (0:ℝ) ∈ zeroPatch E.edges.F.width :=
    (corner_edge_zero (by norm_num) (by linarith [E.edges.F.width_pos])).1
  have hmap : Continuous (fun q : ℝ => ((0:ℝ),-q)) := continuous_const.prodMk continuous_id.neg
  have hn : ∀ᶠ q : ℝ in 𝓝 (0:ℝ), (0,-q) ∈ zeroPatch E.edges.F.width := by
    apply hmap.continuousAt.eventually
    simp only [neg_zero]
    change zeroPatch E.edges.F.width ∈ 𝓝 (diam 0)
    exact (corner_patches_open E.edges.F.width_small).1.mem_nhds hp
  have hsq : ((0:ℝ),0) ∈ openSquare E.edges.F.C₀.radius := by
    constructor <;> constructor <;> linarith [E.edges.F.C₀.radius_pos]
  have hsqmap : Continuous (fun q : ℝ => (q,-q)) := continuous_id.prodMk continuous_id.neg
  have hnq : ∀ᶠ q : ℝ in 𝓝 (0:ℝ), (q,-q) ∈ openSquare E.edges.F.C₀.radius := by
    apply hsqmap.continuousAt.eventually
    simp only [neg_zero]
    change openSquare E.edges.F.C₀.radius ∈ 𝓝 ((0:ℝ),0)
    exact (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hsq
  have heq : (fun q : ℝ => ambientNormal Q S (W.collar.map (0,-q))) =ᶠ[𝓝 (0:ℝ)]
      (fun q => b.val + (E.edges.F.C₀.chart.chart (A.arcs.leftExtension q)).2) := by
    filter_upwards [hn,hnq] with q hq hs
    rw [W.zero hq,Function.comp_apply]
    have he : sourceCornerHomeoZero.symm (0,-q) = (q,-q) := by
      change (0-(-q)/sourceScale 0,(-q)/sourceScale 0) = (q,-q)
      norm_num [sourceScale]
    rw [he]
    exact (corner_patch_normal_coordinates O T Q S a b E.edges.F.C₀ hs).2
  exact heq.hasDerivAt_iff.mpr ((original_zero_upper_normal_data E.edges.F).1.const_add b.val)

theorem one_exchanged_vertical_normal_derivative :
    HasDerivAt (fun q : ℝ => ambientNormal Q S (W.collar.map (1,-q)))
      (cornerUpperNormal O T Q S a b E.edges.F.C₁) 0 := by
  have hp : diam (1:ℝ) ∈ onePatch E.edges.F.width :=
    (corner_edge_one (by norm_num) (by linarith [E.edges.F.width_pos])).1
  have hmap : Continuous (fun q : ℝ => ((1:ℝ),-q)) := continuous_const.prodMk continuous_id.neg
  have hn : ∀ᶠ q : ℝ in 𝓝 (0:ℝ), (1,-q) ∈ onePatch E.edges.F.width := by
    apply hmap.continuousAt.eventually
    simp only [neg_zero]
    change onePatch E.edges.F.width ∈ 𝓝 (diam 1)
    exact (corner_patches_open E.edges.F.width_small).2.mem_nhds hp
  have hsq : ((0:ℝ),0) ∈ openSquare E.edges.F.C₁.radius := by
    constructor <;> constructor <;> linarith [E.edges.F.C₁.radius_pos]
  have hsqmap : Continuous (fun q : ℝ => (q,-q)) := continuous_id.prodMk continuous_id.neg
  have hnq : ∀ᶠ q : ℝ in 𝓝 (0:ℝ), (q,-q) ∈ openSquare E.edges.F.C₁.radius := by
    apply hsqmap.continuousAt.eventually
    simp only [neg_zero]
    change openSquare E.edges.F.C₁.radius ∈ 𝓝 ((0:ℝ),0)
    exact (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hsq
  have heq : (fun q : ℝ => ambientNormal Q S (W.collar.map (1,-q))) =ᶠ[𝓝 (0:ℝ)]
      (fun q => b.val + (E.edges.F.C₁.chart.chart (A.arcs.leftExtension (1-q))).2) := by
    filter_upwards [hn,hnq] with q hq hs
    rw [W.one hq,Function.comp_apply]
    have he : sourceCornerHomeoOne.symm (1,-q) = (q,-q) := by
      change (1-1-(-q)/sourceScale (1-1),(-q)/sourceScale (1-1)) = (q,-q)
      norm_num [sourceScale]
    rw [he]
    exact (corner_patch_normal_coordinates O T Q S a b E.edges.F.C₁ hs).2
  exact heq.hasDerivAt_iff.mpr ((original_one_upper_normal_data E.edges.F).1.const_add b.val)

theorem zero_moving_sheet_line :
    (mfderiv planeModel JFour W.collar.map (upper 0)).range ⊓
      originalSheetTangent Q S b (γR 0) =
      ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) JFour A.arcs.rightExtension 0 1) := by
  have hl := horizontal_line_of_normal_velocity (O:=Q) (T:=S) (a:=b)
    (W.collar.map ∘ sigma) A.arcs.rightExtension γR E.edges.F.right_arc 0
    (cornerUpperNormal O T Q S a b E.edges.F.C₀)
    (original_zero_upper_normal_data E.edges.F).2
    (exchanged_collar_smooth W 0 (by norm_num))
    (by change W.collar.map (sigma (diam 0)) = _
        rw [sigma_diam]
        exact (W.collar.right 0 (by norm_num)).trans (E.edges.F.right_arc 0).symm)
    (exchanged_right_arc_germ W 0 (by norm_num))
    (by simpa [sigma] using zero_exchanged_vertical_normal_derivative W)
  rw [exchanged_collar_range W 0 (by norm_num)] at hl
  exact hl

theorem one_moving_sheet_line :
    (mfderiv planeModel JFour W.collar.map (upper 1)).range ⊓
      originalSheetTangent Q S b (γR 1) =
      ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) JFour A.arcs.rightExtension 1 1) := by
  have hl := horizontal_line_of_normal_velocity (O:=Q) (T:=S) (a:=b)
    (W.collar.map ∘ sigma) A.arcs.rightExtension γR E.edges.F.right_arc 1
    (cornerUpperNormal O T Q S a b E.edges.F.C₁)
    (original_one_upper_normal_data E.edges.F).2
    (exchanged_collar_smooth W 1 (by norm_num))
    (by change W.collar.map (sigma (diam 1)) = _
        rw [sigma_diam]
        exact (W.collar.right 1 (by norm_num)).trans (E.edges.F.right_arc 1).symm)
    (exchanged_right_arc_germ W 1 (by norm_num))
    (by simpa [sigma] using one_exchanged_vertical_normal_derivative W)
  rw [exchanged_collar_range W 1 (by norm_num)] at hl
  exact hl

end Poincare4D.ActualOriginalMovingCleanColumns
