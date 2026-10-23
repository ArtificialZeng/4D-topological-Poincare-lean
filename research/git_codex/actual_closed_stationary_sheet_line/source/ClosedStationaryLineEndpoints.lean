import ClosedStationaryLineCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualClosedStationarySheetLine
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar SameRichCollarGenericDisk ActualOpenEdgeWhitney
open ActualOriginalCollarSheetIsolation ActualTransverseSphereCornerChart PrescribedLocalCornerPatch
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {gammaL gammaR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR}
  (W : OpenWholeCollar O T Q S a b E)

omit [T2Space X] in
/-- Whole ambient-source germ at the first vertex, rather than a one-sided
closed-edge identity. It follows from the original nonlinear corner patch. -/
theorem zero_horizontal_arc_germ :
    (fun q : ℝ => W.collar.map (q,0)) =ᶠ[𝓝 (0:ℝ)] A.arcs.leftExtension := by
  have hp : diam (0:ℝ) ∈ zeroPatch E.edges.F.width :=
    (corner_edge_zero (by norm_num) (by linarith [E.edges.F.width_pos])).1
  have hn := (continuous_id.prodMk (continuous_const (y:=(0:ℝ)))).continuousAt.eventually
    ((corner_patches_open E.edges.F.width_small).1.mem_nhds hp)
  have hi : (0:ℝ) ∈ Ioo (-E.edges.F.C₀.radius) E.edges.F.C₀.radius := by
    constructor <;> linarith [E.edges.F.C₀.radius_pos]
  filter_upwards [hn,isOpen_Ioo.mem_nhds hi] with q hq hqi
  change (q,0) ∈ zeroPatch E.edges.F.width at hq
  rw [W.zero hq,Function.comp_apply]
  have he : sourceCornerHomeoZero.symm (q,0) = (q,0) := by
    change (q-0/sourceScale q,0/sourceScale q) = (q,0)
    simp
  rw [he]
  exact E.edges.F.C₀.patch.first_edge q (abs_le.mpr ⟨hqi.1.le,hqi.2.le⟩)

omit [T2Space X] in
/-- Reversing the original second-corner parameter still gives the SAME
original left arc as a two-sided germ at time 1. -/
theorem one_horizontal_arc_germ :
    (fun q : ℝ => W.collar.map (q,0)) =ᶠ[𝓝 (1:ℝ)] A.arcs.leftExtension := by
  have hp : diam (1:ℝ) ∈ onePatch E.edges.F.width :=
    (corner_edge_one (by norm_num) (by linarith [E.edges.F.width_pos])).1
  have hn := (continuous_id.prodMk (continuous_const (y:=(0:ℝ)))).continuousAt.eventually
    ((corner_patches_open E.edges.F.width_small).2.mem_nhds hp)
  have hi : (0:ℝ) ∈ Ioo (-E.edges.F.C₁.radius) E.edges.F.C₁.radius := by
    constructor <;> linarith [E.edges.F.C₁.radius_pos]
  have hr : Continuous (fun q : ℝ => 1-q) := continuous_const.sub continuous_id
  have ht : ∀ᶠ q : ℝ in 𝓝 (1:ℝ), 1-q ∈ Ioo (-E.edges.F.C₁.radius) E.edges.F.C₁.radius := by
    have hh := hr.continuousAt.eventually (isOpen_Ioo.mem_nhds (show 1-(1:ℝ) ∈ Ioo (-E.edges.F.C₁.radius) E.edges.F.C₁.radius by simpa using hi))
    exact hh
  filter_upwards [hn,ht] with q hq hqi
  change (q,0) ∈ onePatch E.edges.F.width at hq
  rw [W.one hq,Function.comp_apply]
  have he : sourceCornerHomeoOne.symm (q,0) = (1-q,0) := by
    change (1-q-0/sourceScale (1-q),0/sourceScale (1-q)) = (1-q,0)
    simp
  rw [he]
  simpa only [sub_sub_cancel] using
    E.edges.F.C₁.patch.first_edge (1-q) (abs_le.mpr ⟨hqi.1.le,hqi.2.le⟩)

/-- The inward derivative is the original nonzero first-corner normal.
The inverse source chart reads (0,q) as (-q,q); the sign is retained. -/
theorem zero_vertical_normal_derivative :
    HasDerivAt (fun q : ℝ => ambientNormal O T (W.collar.map (0,q)))
      (cornerLowerNormal O T Q S a b E.edges.F.C₀) 0 := by
  have hp : diam (0:ℝ) ∈ zeroPatch E.edges.F.width :=
    (corner_edge_zero (by norm_num) (by linarith [E.edges.F.width_pos])).1
  have hmap : Continuous (fun q : ℝ => ((0:ℝ),q)) := continuous_const.prodMk continuous_id
  have hn := hmap.continuousAt.eventually
    ((corner_patches_open E.edges.F.width_small).1.mem_nhds hp)
  have hsq : ((0:ℝ),0) ∈ openSquare E.edges.F.C₀.radius := by
    constructor <;> constructor <;> linarith [E.edges.F.C₀.radius_pos]
  have hsqmap : Continuous (fun q : ℝ => (-q,q)) := continuous_id.neg.prodMk continuous_id
  have hnq : ∀ᶠ q : ℝ in 𝓝 (0:ℝ),(-q,q) ∈ openSquare E.edges.F.C₀.radius := by
    have ho : IsOpen (openSquare E.edges.F.C₀.radius) := isOpen_Ioo.prod isOpen_Ioo
    apply hsqmap.continuousAt.eventually
    exact ho.mem_nhds (by simpa only [neg_zero] using hsq)
  have heq : (fun q : ℝ => ambientNormal O T (W.collar.map (0,q))) =ᶠ[𝓝 (0:ℝ)]
      (fun q => a.val + (E.edges.F.C₀.chart.chart (A.arcs.rightExtension q)).1) := by
    filter_upwards [hn,hnq] with q hq hs
    rw [W.zero hq,Function.comp_apply]
    have he : sourceCornerHomeoZero.symm (0,q) = (-q,q) := by
      change (0-q/sourceScale 0,q/sourceScale 0) = (-q,q)
      norm_num [sourceScale]
    rw [he]
    exact (corner_patch_normal_coordinates O T Q S a b E.edges.F.C₀ hs).1
  exact heq.hasDerivAt_iff.mpr ((original_zero_normal_data E.edges.F).2.1.const_add a.val)

/-- The second corner uses its actual reversed old right arc. Its derivative
is supplied by original_one_normal_data; no endpoint sign is discarded. -/
theorem one_vertical_normal_derivative :
    HasDerivAt (fun q : ℝ => ambientNormal O T (W.collar.map (1,q)))
      (cornerLowerNormal O T Q S a b E.edges.F.C₁) 0 := by
  have hp : diam (1:ℝ) ∈ onePatch E.edges.F.width :=
    (corner_edge_one (by norm_num) (by linarith [E.edges.F.width_pos])).1
  have hmap : Continuous (fun q : ℝ => ((1:ℝ),q)) := continuous_const.prodMk continuous_id
  have hn := hmap.continuousAt.eventually
    ((corner_patches_open E.edges.F.width_small).2.mem_nhds hp)
  have hsq : ((0:ℝ),0) ∈ openSquare E.edges.F.C₁.radius := by
    constructor <;> constructor <;> linarith [E.edges.F.C₁.radius_pos]
  have hsqmap : Continuous (fun q : ℝ => (-q,q)) := continuous_id.neg.prodMk continuous_id
  have hnq : ∀ᶠ q : ℝ in 𝓝 (0:ℝ),(-q,q) ∈ openSquare E.edges.F.C₁.radius := by
    have ho : IsOpen (openSquare E.edges.F.C₁.radius) := isOpen_Ioo.prod isOpen_Ioo
    apply hsqmap.continuousAt.eventually
    exact ho.mem_nhds (by simpa only [neg_zero] using hsq)
  have heq : (fun q : ℝ => ambientNormal O T (W.collar.map (1,q))) =ᶠ[𝓝 (0:ℝ)]
      (fun q => a.val + (E.edges.F.C₁.chart.chart (A.arcs.rightExtension (1-q))).1) := by
    filter_upwards [hn,hnq] with q hq hs
    rw [W.one hq,Function.comp_apply]
    have he : sourceCornerHomeoOne.symm (1,q) = (-q,q) := by
      change (1-1-q/sourceScale (1-1),q/sourceScale (1-1)) = (-q,q)
      norm_num [sourceScale]
    rw [he]
    exact (corner_patch_normal_coordinates O T Q S a b E.edges.F.C₁ hs).1
  exact heq.hasDerivAt_iff.mpr ((original_one_normal_data E.edges.F).2.1.const_add a.val)

/-- Actual first-vertex tangent intersection on the original native sheets. -/
theorem zero_stationary_sheet_line :
    (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam 0)).range ⊓
        originalSheetTangent O T a (gammaL 0) =
      ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension 0 1) := by
  apply horizontal_line_of_normal_velocity W.collar.map A.arcs.leftExtension gammaL
    E.edges.F.left_arc 0 (cornerLowerNormal O T Q S a b E.edges.F.C₀)
    (original_zero_normal_data E.edges.F).2.2
    (actual_whole_edges_smooth W (by norm_num)).1
  · exact (W.collar.left 0 (by norm_num)).trans (E.edges.F.left_arc 0).symm
  · exact zero_horizontal_arc_germ W
  · exact zero_vertical_normal_derivative W

/-- Actual second-vertex tangent intersection, with the original arc
parameter (not the reversed corner parameter) in the conclusion. -/
theorem one_stationary_sheet_line :
    (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam 1)).range ⊓
        originalSheetTangent O T a (gammaL 1) =
      ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension 1 1) := by
  apply horizontal_line_of_normal_velocity W.collar.map A.arcs.leftExtension gammaL
    E.edges.F.left_arc 1 (cornerLowerNormal O T Q S a b E.edges.F.C₁)
    (original_one_normal_data E.edges.F).2.2
    (actual_whole_edges_smooth W (by norm_num)).1
  · exact (W.collar.left 1 (by norm_num)).trans (E.edges.F.left_arc 1).symm
  · exact one_horizontal_arc_germ W
  · exact one_vertical_normal_derivative W

end Poincare4D.ActualClosedStationarySheetLine
