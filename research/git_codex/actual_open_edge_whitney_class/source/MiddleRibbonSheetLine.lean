import OriginalJoinLineConsumer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOpenEdgeWhitney
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {a : NormalBall r} {γ : ℝ → CellBoundary 3} {u v : E2}

/-- The actual middle map of the old complete edge, with its old default. -/
def ribbonExtension (P : IntervalBridgeRibbon O T a γ u v) (d : X) :
    WholeWhitneyCollar.Plane → X :=
  extendOpen (normalRibbonStrip P.width) (fun z => (P.map z).val) d

theorem ribbon_axis_in (P : IntervalBridgeRibbon O T a γ u v) (t : ℝ) :
    (0,t) ∈ normalRibbonStrip P.width :=
  ⟨⟨by linarith [P.width_pos],by linarith [P.width_pos]⟩,trivial⟩

theorem ribbon_extension_edge (P : IntervalBridgeRibbon O T a γ u v) (d : X) (t : ℝ) :
    ribbonExtension P d (0,t) = normalSlice O T a (γ t) := by
  exact (extend_open_apply (normalRibbonStrip P.width) _ d
    ⟨(0,t),ribbon_axis_in P t⟩).trans (P.edge t)

/-- Both true native derivative columns; all angular corrections remain in D. -/
theorem actual_ribbon_normal_derivative_columns
    (P : IntervalBridgeRibbon O T a γ u v) (d : X) (t : ℝ) :
    let D := mfderiv planeModel (𝓡∂ 4) (ribbonExtension P d) (0,t)
    let N := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T)
      (ribbonExtension P d (0,t))
    N (D (1,0)) = P.normal t ∧ N (D (0,1)) = 0 := by
  let F := ribbonExtension P d
  let G := ambientNormal O T
  let f : WholeWhitneyCollar.Plane → E2 := fun z => a.val + z.1 • P.normal z.2
  have hPs : ContMDiff planeModel (𝓡∂ 4) ∞ (fun z => (P.map z).val) :=
    (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=O)).comp P.smooth
  have hF := ((extend_open_smooth (normalRibbonStrip P.width) _ d hPs)
    (0,t) (ribbon_axis_in P t)).contMDiffAt
      ((normalRibbonStrip P.width).isOpen.mem_nhds (ribbon_axis_in P t))
  have hG : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2) ∞ G (F (0,t)) := by
    apply ambientNormal_smoothAt O T
    change ribbonExtension P d (0,t) ∈ O
    rw [ribbon_extension_edge P d t]
    exact (T (a,γ t)).property
  have he : G ∘ F =ᶠ[𝓝 (0,t)] f := by
    filter_upwards [(normalRibbonStrip P.width).isOpen.mem_nhds (ribbon_axis_in P t)] with z hz
    let q : normalRibbonStrip P.width := ⟨z,hz⟩
    change ambientNormal O T (ribbonExtension P d z) = a.val + z.1 • P.normal z.2
    rw [show ribbonExtension P d z=(P.map q).val from extend_open_apply _ _ _ q]
    simpa only [ambientNormal, dite_eq_left (P.map q).property] using P.normal_eq q
  have hdf := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=((0:ℝ),t))).fun_smul
    (((P.normal_smooth.differentiable (by simp)) t).hasFDerivAt.comp (0,t) hasFDerivAt_snd)).const_add a.val
  change HasFDerivAt f _ (0,t) at hdf
  have hcomp := hdf.congr_of_eventuallyEq he
  have hchain := mfderiv_comp (0,t) (hG.mdifferentiableAt (by simp))
    (hF.mdifferentiableAt (by simp))
  constructor
  · change (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) G (F (0,t)))
      ((mfderiv planeModel (𝓡∂ 4) F (0,t)) (1,0)) = P.normal t
    rw [←ContinuousLinearMap.comp_apply,←hchain,mfderiv_eq_fderiv]
    change fderiv ℝ (G ∘ F) (0,t) (1,0) = P.normal t
    rw [hcomp.fderiv]
    simp
  · change (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) G (F (0,t)))
      ((mfderiv planeModel (𝓡∂ 4) F (0,t)) (0,1)) = 0
    rw [←ContinuousLinearMap.comp_apply,←hchain,mfderiv_eq_fderiv]
    change fderiv ℝ (G ∘ F) (0,t) (0,1) = 0
    rw [hcomp.fderiv]
    simp

/-- The entire original middle edge has the actual sheet intersection line. -/
theorem actual_ribbon_sheet_line
    (P : IntervalBridgeRibbon O T a γ u v) (d : X) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    let D := mfderiv planeModel (𝓡∂ 4) (ribbonExtension P d) (0,t)
    let L := originalSheetTangent O T a (γ t)
    D.range ⊓ L = ℝ ∙ D (0,1) ∧
      Module.finrank ℝ (quotientSheetImage D L) = 1 := by
  let D := mfderiv planeModel (𝓡∂ 4) (ribbonExtension P d) (0,t)
  let N := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (ribbonExtension P d (0,t))
  have hn := actual_ribbon_normal_derivative_columns P d t
  have hker : N.ker = originalSheetTangent O T a (γ t) := by
    dsimp [N]
    rw [ribbon_extension_edge P d t]
    exact ambientNormal_ker_eq_slice_range O T a (γ t)
  have hinter : D.range ⊓ originalSheetTangent O T a (γ t) = ℝ ∙ D (0,1) := by
    rw [←hker]
    exact actual_edge_tangent_intersection D N (P.normal_ne_zero t) hn.1 hn.2
  have hL : Module.finrank ℝ (originalSheetTangent O T a (γ t)) = 2 := by
    change Module.finrank ℝ (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γ t)).range = 2
    rw [LinearMap.finrank_range_of_inj (normalSlice_derivative_injective O T a (γ t))]
    change Module.finrank ℝ E2 = 2
    simp [E2]
  have hPs : ContMDiff planeModel (𝓡∂ 4) ∞ (fun z => (P.map z).val) :=
    (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=O)).comp P.smooth
  have hD : Injective D := extend_open_rank _ _ d hPs (ribbon_axis_in P t)
    (P.rank ⟨(0,t),ribbon_axis_in P t⟩ ht)
  have hτ : D (0,1) ≠ 0 := by
    intro h
    have he : ((0:ℝ),(1:ℝ)) = (0,0) := hD (h.trans (map_zero D).symm)
    have := congrArg Prod.snd he
    norm_num at this
  exact ⟨hinter,quotient_sheet_image_finrank D _ hL hτ hinter⟩

/-- The upper prescription uses a genuine normal-to-sheet representative,
not the image of the upper sheet tangent plane. -/
theorem actual_ribbon_normal_quarter_class
    (P : IntervalBridgeRibbon O T a γ u v) (d : X) (t : ℝ) :
    (Submodule.Quotient.mk (tubeCoordinateLift O T a (γ t)
      (normalQuarterTurn (P.normal t))) :
      TangentSpace (𝓡∂ 4) (ribbonExtension P d (0,t)) ⧸
        (mfderiv planeModel (𝓡∂ 4) (ribbonExtension P d) (0,t)).range) ≠ 0 := by
  let D := mfderiv planeModel (𝓡∂ 4) (ribbonExtension P d) (0,t)
  let N := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (ribbonExtension P d (0,t))
  have hn := actual_ribbon_normal_derivative_columns P d t
  apply quarter_turn_class_ne_zero D N (P.normal t) (P.normal_ne_zero t) hn.1 hn.2
  dsimp [N]
  rw [ribbon_extension_edge P d t]
  exact tubeCoordinateLift_reading O T a (γ t) (normalQuarterTurn (P.normal t))

/-- The original varying quarter-turn normal representative is continuous
in the true native tangent bundle along the entire original sphere curve. -/
theorem actual_ribbon_quarter_lift_continuous
    (P : IntervalBridgeRibbon O T a γ u v) :
    Continuous (fun t : ℝ =>
      (⟨normalSlice O T a (γ t),tubeCoordinateLift O T a (γ t)
        (normalQuarterTurn (P.normal t))⟩ : TangentBundle (𝓡∂ 4) X)) := by
  apply tubeCoordinateLift_continuous O T a γ (actual_ribbon_curve_continuous P)
  change Continuous (fun t => WithLp.toLp 2 ![-(P.normal t) 1,(P.normal t) 0])
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun t : ℝ => -(P.normal t) 1)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp P.normal_smooth.continuous).neg
  · change Continuous (fun t : ℝ => (P.normal t) 0)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp P.normal_smooth.continuous

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_ribbon_sheet_line
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_ribbon_normal_quarter_class
