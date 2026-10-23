import OriginalStationarySourceTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalStationarySourceChart
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualNativeStartData
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {r : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {a : NormalBall r} {γ : ℝ → CellBoundary 3} {u v : E2}

/-- The literal zero-normal section of the original ribbon strip. -/
def ribbonAxis (P : IntervalBridgeRibbon O T a γ u v) (t : ℝ) :
    normalRibbonStrip P.width :=
  ⟨(0,t),⟨by constructor <;> linarith [P.width_pos],trivial⟩⟩

omit [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] in
theorem ribbonAxis_smooth (P : IntervalBridgeRibbon O T a γ u v) :
    ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ (ribbonAxis P) := by
  apply (ContMDiff.subtypeVal_comp_iff (normalRibbonStrip P.width) (ribbonAxis P)).mp
  exact (contDiff_const.prodMk contDiff_id).contMDiff

omit [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- Smoothness of gamma is recovered from the given actual ribbon's base equation. -/
theorem ribbon_source_smooth (P : IntervalBridgeRibbon O T a γ u v) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ := by
  have hs := contMDiff_snd.comp (T.symm.contMDiff.comp (P.smooth.comp (ribbonAxis_smooth P)))
  have he : (fun t => (T.symm (P.map (ribbonAxis P t))).2) = γ :=
    funext (fun t => P.base_eq (ribbonAxis P t))
  exact he ▸ hs

omit [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- Rank on the original zero section follows by differentiating its exact
edge identity. No four-dimensional ribbon is relabelled as a source chart. -/
theorem ribbon_source_rank (P : IntervalBridgeRibbon O T a γ u v)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t) := by
  let time : normalRibbonStrip P.width → ℝ := fun z => z.val.2
  have htime : ContMDiff planeModel 𝓘(ℝ,ℝ) ∞ time :=
    (show ContMDiff planeModel 𝓘(ℝ,ℝ) ∞ (Prod.snd : WholeWhitneyCollar.Plane → ℝ) from
      contDiff_snd.contMDiff).comp contMDiff_subtype_val
  have hi := ribbonAxis_smooth P
  have hchain := mfderiv_comp t (htime.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have hinjcomp : Injective ((mfderiv planeModel 𝓘(ℝ,ℝ) time (ribbonAxis P t)).comp
      (mfderiv 𝓘(ℝ,ℝ) planeModel (ribbonAxis P) t)) := by
    rw [← hchain]
    change Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) id t)
    rw [mfderiv_id]
    exact Function.injective_id
  have hinjaxis : Injective (mfderiv 𝓘(ℝ,ℝ) planeModel (ribbonAxis P) t) := by
    intro x y h
    exact hinjcomp (congrArg (mfderiv planeModel 𝓘(ℝ,ℝ) time (ribbonAxis P t)) h)
  have hm : ContMDiff planeModel (𝓡∂ 4) ∞ (fun z => (P.map z).val) :=
    contMDiff_subtype_val.comp P.smooth
  have hedge : (fun t => (P.map (ribbonAxis P t)).val) = normalSlice O T a ∘ γ :=
    funext P.edge
  have haxis : Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
      (normalSlice O T a ∘ γ) t) := by
    rw [← hedge]
    change Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) ((fun z => (P.map z).val) ∘ ribbonAxis P) t)
    rw [mfderiv_comp t (hm.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))]
    exact (P.rank (ribbonAxis P t) ht).comp hinjaxis
  rw [mfderiv_comp t ((normalSlice_smooth O T a).mdifferentiableAt (by simp))
    ((ribbon_source_smooth P).mdifferentiableAt (by simp))] at haxis
  intro x y h
  exact haxis (congrArg (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γ t)) h)

end Poincare4D.ActualOriginalStationarySourceChart
