import SourceRangeTransport
import CornerUpperJoinBridge
import OpenEqOnRestrictions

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
open OpenEqOnWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

/-- Genuine along-axis chain rule, at the same actual base point. -/
theorem axis_derivative_of_germ (f : WholeWhitneyCollar.Plane → X) (A : ℝ → X)
    (t : ℝ) (hf : ContMDiffAt planeModel (𝓡∂ 4) ∞ f (0,t))
    (he : (fun q : ℝ => f (0,q)) =ᶠ[𝓝 t] A) :
    (mfderiv planeModel (𝓡∂ 4) f (0,t)) (0,1) =
      (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t) 1 := by
  let i : ℝ → WholeWhitneyCollar.Plane := fun q => (0,q)
  have hi : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ i :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hdi : mfderiv 𝓘(ℝ,ℝ) planeModel i t 1 = (0,1) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ i t 1 = (0,1)
    have hd : HasFDerivAt i ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
      (hasFDerivAt_const (0:ℝ) t).prodMk (hasFDerivAt_id t)
    rw [hd.fderiv]
    rfl
  have hc := mfderiv_comp t (hf.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have hh := DFunLike.congr_fun hc 1
  have hg := he.mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=𝓡∂ 4)
  change mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (f ∘ i) t = _ at hg
  rw [hg] at hh
  change (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t) 1 =
    (mfderiv planeModel (𝓡∂ 4) f (0,t))
      ((mfderiv 𝓘(ℝ,ℝ) planeModel i t) 1) at hh
  rw [hdi] at hh
  exact hh.symm

variable {r : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {a : NormalBall r} {γ : ℝ → CellBoundary 3} {u v : E2}

/-- Join geometry now expressed using the derivative of the literal OLD arc,
not just an internal source-axis vector. -/
theorem actual_join_old_arc_line {last : Bool} {η : ℝ}
    {P : IntervalBridgeRibbon O T a γ u v} {hw : η ≤ P.width}
    {K : WholeWhitneyCollar.Plane → X}
    {params : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    {f : ℝ → E2} {ν : E2}
    (J : ActualTubeJoin last η O T a γ P hw K params f ν)
    (d : X) (A : ℝ → X) (hA : ∀ t, normalSlice O T a (γ t) = A t)
    {t : ℝ} (ht : cornerTime last t ∈ Ioo (-η) η)
    (hline : JoinSheetLine J d t) :
    let D := mfderiv planeModel (𝓡∂ 4) (joinExtension J d) (0,t)
    let L := originalSheetTangent O T a (γ t)
    D.range ⊓ L = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t 1) ∧
      Module.finrank ℝ (quotientSheetImage D L) = 1 := by
  have hf := ((join_extension_smooth J d) (0,t) (join_axis_in J ht)).contMDiffAt
    ((joinOpen J).isOpen.mem_nhds (join_axis_in J ht))
  have he : (fun q : ℝ => joinExtension J d (0,q)) =ᶠ[𝓝 t] A := by
    have hn := (corner_time_smooth last).continuous.continuousAt.eventually
      (isOpen_Ioo.mem_nhds ht)
    filter_upwards [hn] with q hq
    exact (join_extension_edge J d hq).trans (hA q)
  have hd := axis_derivative_of_germ (joinExtension J d) A t hf he
  exact ⟨hline.1.trans (congrArg (fun v => ℝ ∙ v) hd),hline.2⟩

/-- Same old-arc derivative for every point of the actual middle ribbon. -/
theorem actual_ribbon_old_arc_line (P : IntervalBridgeRibbon O T a γ u v)
    (d : X) (A : ℝ → X) (hA : ∀ t, normalSlice O T a (γ t) = A t)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let D := mfderiv planeModel (𝓡∂ 4) (ribbonExtension P d) (0,t)
    let L := originalSheetTangent O T a (γ t)
    D.range ⊓ L = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t 1) ∧
      Module.finrank ℝ (quotientSheetImage D L) = 1 := by
  have hPs : ContMDiff planeModel (𝓡∂ 4) ∞ (fun z => (P.map z).val) :=
    (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=O)).comp P.smooth
  have hf := ((extend_open_smooth (normalRibbonStrip P.width) _ d hPs)
    (0,t) (ribbon_axis_in P t)).contMDiffAt
      ((normalRibbonStrip P.width).isOpen.mem_nhds (ribbon_axis_in P t))
  have hd := axis_derivative_of_germ (ribbonExtension P d) A t hf
    (Filter.Eventually.of_forall (fun q => (ribbon_extension_edge P d q).trans (hA q)))
  have hline := actual_ribbon_sheet_line P d ht
  exact ⟨hline.1.trans (congrArg (fun v => ℝ ∙ v) hd),hline.2⟩

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_join_old_arc_line
