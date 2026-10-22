import ActualTubeNormalClass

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
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

private theorem actual_corner_coordinate_derivatives {p : X}
    {A B : ℝ → X} {src : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    (C : CornerPiece O T Q S a b p A B src)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hA0 : A 0 = p) (hB0 : B 0 = p) :
    ((C.chart.chart (B 0)).1 = 0 ∧
      HasDerivAt (fun σ => (C.chart.chart (B σ)).1) (cornerLowerNormal O T Q S a b C) 0) ∧
    ((C.chart.chart (A 0)).2 = 0 ∧
      HasDerivAt (fun σ => (C.chart.chart (A σ)).2) (cornerUpperNormal O T Q S a b C) 0) := by
  have h0 : (0 : ℝ) ∈ Ioo (-2*C.radius) (2*C.radius) := by
    constructor <;> linarith [C.radius_pos]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [hB0,C.chart.center_eq]; rfl
  · exact (chart_curve_differentiableAt O T Q S a b C.chart B hB 0
      (C.patch.curves_source 0 h0).2).fst.hasFDerivAt.hasDerivAt
  · rw [hA0,C.chart.center_eq]; rfl
  · exact (chart_curve_differentiableAt O T Q S a b C.chart A hA 0
      (C.patch.curves_source 0 h0).1).snd.hasFDerivAt.hasDerivAt

/-- All original joins: exact ACTUAL sheet tangent intersection and
ONE-dimensional sheet image in the actual native disk quotient. No new
line/frame, all-real source regularity, or desired rank is a raw premise. -/
theorem four_actual_join_sheet_lines
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (F : FourCornerJoins O T Q S a b A γL γR) :
    (∀ t, t ∈ Ioo (-F.width) F.width →
      JoinSheetLine F.zeroLower (A.arcs.leftExtension 0) t) ∧
    (∀ t, t ∈ Ioo (-F.width) F.width →
      JoinSheetLine F.zeroUpper (A.arcs.leftExtension 0) t) ∧
    (∀ t, 1-t ∈ Ioo (-F.width) F.width →
      JoinSheetLine F.oneLower (A.arcs.leftExtension 0) t) ∧
    (∀ t, 1-t ∈ Ioo (-F.width) F.width →
      JoinSheetLine F.oneUpper (A.arcs.leftExtension 0) t) := by
  have h0 := actual_corner_coordinate_derivatives O T Q S a b F.C₀
    A.arcs.left_smooth A.arcs.right_smooth A.left_zero (A.right_zero.trans A.meet₀.symm)
  have hsL : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun t => A.arcs.leftExtension (1-t)) :=
    A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id)
  have hsR : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun t => A.arcs.rightExtension (1-t)) :=
    A.arcs.right_smooth.comp (contMDiff_const.sub contMDiff_id)
  have h1 := actual_corner_coordinate_derivatives O T Q S a b F.C₁ hsL hsR
    (by simpa only [sub_zero] using A.left_one)
    (by simpa only [sub_zero] using A.right_one.trans A.meet₁.symm)
  have hv0 := corner_normal_velocities_at_zero O T Q S a b F.C₀
    A.arcs.left_smooth A.arcs.right_smooth A.left_sheet A.right_sheet
  have hv1 := corner_normal_velocities_at_zero O T Q S a b F.C₁ hsL hsR
    (fun t => A.left_sheet (1-t)) (fun t => A.right_sheet (1-t))
  have hr := four_actual_join_axes_regular_local O T Q S a b A F
  exact ⟨fun t ht => actual_join_sheet_line F.zeroLower _ h0.1.2 h0.1.1 hv0.1 ht (hr.1 t ht),
    fun t ht => actual_join_sheet_line F.zeroUpper _ h0.2.2 h0.2.1 hv0.2 ht (hr.2.1 t ht),
    fun t ht => actual_join_sheet_line F.oneLower _ h1.1.2 h1.1.1 hv1.1 ht (hr.2.2.1 t ht),
    fun t ht => actual_join_sheet_line F.oneUpper _ h1.2.2 h1.2.1 hv1.2 ht (hr.2.2.2 t ht)⟩

/-- Expanded ORIGINAL A-only consumer; actual joined maps are constructed
internally. This covers every true local join-edge point, but it does NOT
yet claim whole-edge paste transport or the upper normal Whitney section. -/
theorem original_four_join_sheet_lines (A : TubeArcData O T Q S a b) :
    ∃ (γL γR : ℝ → CellBoundary 3) (F : FourCornerJoins O T Q S a b A γL γR),
      (∀ t, t ∈ Ioo (-F.width) F.width → JoinSheetLine F.zeroLower (A.arcs.leftExtension 0) t) ∧
      (∀ t, t ∈ Ioo (-F.width) F.width → JoinSheetLine F.zeroUpper (A.arcs.leftExtension 0) t) ∧
      (∀ t, 1-t ∈ Ioo (-F.width) F.width → JoinSheetLine F.oneLower (A.arcs.leftExtension 0) t) ∧
      (∀ t, 1-t ∈ Ioo (-F.width) F.width → JoinSheetLine F.oneUpper (A.arcs.leftExtension 0) t) := by
  obtain ⟨γL,γR,⟨F⟩⟩ := original_raw_four_actual_joins O T Q S a b A
  exact ⟨γL,γR,F,four_actual_join_sheet_lines O T Q S a b A F⟩

/-- The retained actual middle ribbon itself proves continuity of its
original sphere lift, using its true inverse-tube base equation. -/
theorem actual_ribbon_curve_continuous {r : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
    {a : NormalBall r} {γ : ℝ → CellBoundary 3} {u v : E2}
    (P : IntervalBridgeRibbon O T a γ u v) : Continuous γ := by
  let axis : ℝ → normalRibbonStrip P.width := fun t =>
    ⟨(0,t),⟨by constructor <;> linarith [P.width_pos],trivial⟩⟩
  have hi : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ axis := by
    apply (ContMDiff.subtypeVal_comp_iff (normalRibbonStrip P.width) axis).mp
    exact (contDiff_const.prodMk contDiff_id).contMDiff
  have hh := contMDiff_snd.comp (T.symm.contMDiff.comp (P.smooth.comp hi))
  have he : (fun t => (T.symm (P.map (axis t))).2) = γ :=
    funext (fun t => P.base_eq (axis t))
  exact he ▸ hh.continuous

/-- The UPPER join classes use the original SECOND tube's actual NORMAL
quarter-turn lifts, not its sheet tangent line. Both representative fields
are continuous along the entire original sphere arc; their classes are
nonzero on their true zero/one local join domains. -/
theorem four_actual_joins_upper_normal_classes
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (F : FourCornerJoins O T Q S a b A γL γR) :
    Continuous (fun t : ℝ =>
      (⟨normalSlice Q S b (γR t),tubeCoordinateLift Q S b (γR t)
        (normalQuarterTurn (cornerUpperNormal O T Q S a b F.C₀))⟩ : TangentBundle (𝓡∂ 4) X)) ∧
    Continuous (fun t : ℝ =>
      (⟨normalSlice Q S b (γR t),tubeCoordinateLift Q S b (γR t)
        (normalQuarterTurn (cornerUpperNormal O T Q S a b F.C₁))⟩ : TangentBundle (𝓡∂ 4) X)) ∧
    (∀ t, t ∈ Ioo (-F.width) F.width →
      (Submodule.Quotient.mk (tubeCoordinateLift Q S b (γR t)
        (normalQuarterTurn (cornerUpperNormal O T Q S a b F.C₀))) :
        VFour ⧸ (mfderiv planeModel (𝓡∂ 4)
          (joinExtension F.zeroUpper (A.arcs.leftExtension 0)) (0,t)).range) ≠ 0) ∧
    (∀ t, 1-t ∈ Ioo (-F.width) F.width →
      (Submodule.Quotient.mk (tubeCoordinateLift Q S b (γR t)
        (normalQuarterTurn (cornerUpperNormal O T Q S a b F.C₁))) :
        VFour ⧸ (mfderiv planeModel (𝓡∂ 4)
          (joinExtension F.oneUpper (A.arcs.leftExtension 0)) (0,t)).range) ≠ 0) := by
  have h0 := actual_corner_coordinate_derivatives O T Q S a b F.C₀
    A.arcs.left_smooth A.arcs.right_smooth A.left_zero (A.right_zero.trans A.meet₀.symm)
  have hsL : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun t => A.arcs.leftExtension (1-t)) :=
    A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id)
  have hsR : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun t => A.arcs.rightExtension (1-t)) :=
    A.arcs.right_smooth.comp (contMDiff_const.sub contMDiff_id)
  have h1 := actual_corner_coordinate_derivatives O T Q S a b F.C₁ hsL hsR
    (by simpa only [sub_zero] using A.left_one)
    (by simpa only [sub_zero] using A.right_one.trans A.meet₁.symm)
  have hv0 := corner_normal_velocities_at_zero O T Q S a b F.C₀
    A.arcs.left_smooth A.arcs.right_smooth A.left_sheet A.right_sheet
  have hv1 := corner_normal_velocities_at_zero O T Q S a b F.C₁ hsL hsR
    (fun t => A.left_sheet (1-t)) (fun t => A.right_sheet (1-t))
  have hγ := actual_ribbon_curve_continuous F.V
  exact ⟨tubeCoordinateLift_continuous Q S b γR hγ _ continuous_const,
    tubeCoordinateLift_continuous Q S b γR hγ _ continuous_const,
    fun t ht => actual_join_normal_quarter_class Q S b F.zeroUpper _ h0.2.2 h0.2.1 hv0.2 ht,
    fun t ht => actual_join_normal_quarter_class Q S b F.oneUpper _ h1.2.2 h1.2.1 hv1.2 ht⟩

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.original_four_join_sheet_lines
