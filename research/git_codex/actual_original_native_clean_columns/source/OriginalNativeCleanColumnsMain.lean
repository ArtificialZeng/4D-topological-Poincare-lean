import OriginalNativeCleanColumnsCore
import HalfDiskTangentCore
import ClearedSourceChartTangentCore
import ClosedStationaryLineConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalNativeCleanColumns
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ActualRoundLensSource ActualRoundLensImageTransport ActualOriginalCollarSheetIsolation
open ManifoldArcRealization.FiniteFamilyDiskClearing
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open ActualOriginalStationarySourceChart ActualNativeSheetProducerSpec
open ActualClearedStationaryOpenGerm ActualOriginalHalfDiskTangentTransport
open ActualClearedSourceChartTangent ActualClosedStationarySheetLine ActualOpenEdgeWhitney


/-- Same original source-chart choice, same cleared sphere, every earlier primitive,
and actual native three-column independence on the entire closed interval. -/
theorem originalNativeCleanColumnsTarget_holds : originalNativeCleanColumnsTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B hRich f g hf hArc α hα cleared hagree
  obtain ⟨hclosed,hfib,hgerm,havoid⟩ := originalClearedBoundaryFibersTarget_holds X r s O T Q S a b A
    γL γR E W F N B hRich f g hf hArc α hα cleared hagree
  obtain ⟨c,J,hJ,hIJ,htarg,haxis,hc,hshared⟩ :=
    ActualOriginalStationaryOpenGerm.originalStationaryOpenGermTarget_holds
      X r s O T Q S a b A γL γR E W F N B
  have hsourceGerm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      cleared =ᶠ[𝓝 (c.symm (t:ℂ))] originalSphereMap O T a := by
    rw [haxis]
    exact hgerm ⟨(t+1)/2,by constructor <;> linarith [ht.1,ht.2]⟩
  have hshared' (t : ℝ) (ht : t ∈ J) :
      originalSphereMap O T a (c.symm (t:ℂ)) =
        globalHalfDiskMap B.beta (WhitneyBoundaryRealization.UpperArc.circle t) :=
    hshared t ht
  obtain ⟨J',hJ',hIJ',_,htarg',hshared'⟩ := clearedStationaryOpenGermTarget_holds
    (originalSphereMap O T a) cleared c (globalHalfDiskMap B.beta) J hJ hIJ htarg
    hshared' hsourceGerm
  have hcircle (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      globalHalfDiskMap B.beta (WhitneyBoundaryRealization.UpperArc.circle t) =
        B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam ((t+1)/2))) := by
    rw [globalHalfDiskMap_eqOn B.beta (upperHalfDisk_subset_strip
      (show WhitneyBoundaryRealization.UpperArc.circle t ∈ upperHalfDisk from
        ⟨by simp, WhitneyBoundaryRealization.UpperArc.circle_im_nonneg ht⟩))]
    change B.beta (planeCoordinates.symm (originalCoordinates
      (WhitneyBoundaryRealization.UpperArc.circle t))) = _
    rw [originalCoordinates_circle]
  have hreal (t : ℝ) : globalHalfDiskMap B.beta (t:ℂ) =
      B.beta (planeCoordinates.symm (upper ((t+1)/2))) := by
    rw [globalHalfDiskMap_eqOn B.beta (show (t:ℂ) ∈ preservedStrip by change -(1/2:ℝ)<0; norm_num)]
    change B.beta (planeCoordinates.symm (originalCoordinates (t:ℂ))) = _
    rw [originalCoordinates_real]
  refine ⟨hclosed,globalHalfDiskMap_smooth B.smooth,?_,c,J',hJ',hIJ',htarg',hshared',?_,?_,?_⟩
  · intro z hz
    rw [globalHalfDiskMap_mfderiv B.beta (upperHalfDisk_subset_strip hz)]
    exact actual_original_halfDisk_rank B z hz
  · intro t ht
    let u : unitInterval := ⟨(t+1)/2,by constructor <;> linarith [ht.1,ht.2]⟩
    have hct : c (γL u) = (t:ℂ) := by
      rw [(hc u).2]
      congr 1
      dsimp [u]
      ring
    have hctarg : (t:ℂ) ∈ c.target := hct ▸ c.map_source (hc u).1
    have hinv : c.symm (t:ℂ) = γL u := by
      rw [← hct]
      exact c.left_inv (hc u).1
    refine ⟨hctarg,?_,?_⟩
    · intro x
      rw [hcircle t ht,hinv]
      exact hfib u x
    · rw [hinv]
      exact hgerm u
  · intro t ht
    let u : unitInterval := ⟨(t+1)/2,by constructor <;> linarith [ht.1,ht.2]⟩
    have hu0 : u ≠ 0 := by
      intro he
      have hv := congrArg Subtype.val he
      dsimp [u] at hv
      linarith [ht.1]
    have hu1 : u ≠ 1 := by
      intro he
      have hv := congrArg Subtype.val he
      dsimp [u] at hv
      linarith [ht.2]
    rw [hreal t]
    exact havoid u hu0 hu1
  · intro t ht
    let u : ℝ := (t+1)/2
    have hu : u ∈ Icc (0:ℝ) 1 := by
      dsimp [u]
      constructor <;> linarith [ht.1,ht.2]
    let D : ℂ → X := globalHalfDiskMap B.beta ∘ WhitneyBoundaryRealization.UpperArc.radial
    let G : ℂ → X := cleared ∘ c.symm
    have hD : ContMDiffAt IPlane JFour ∞ D (t:ℂ) :=
      ((globalHalfDiskMap_smooth B.smooth).comp
        WhitneyBoundaryRealization.UpperArc.contDiff_radial.contMDiff).contMDiffAt
    have hg := clearedSourceChartTangentTarget_holds X r O T a c cleared (t:ℂ)
      (htarg' t (hIJ' ht)) (hsourceGerm t ht)
    have hcommonGerm : (fun q : ℝ => D (q:ℂ)) =ᶠ[𝓝 t] (fun q : ℝ => G (q:ℂ)) := by
      filter_upwards [hJ'.mem_nhds (hIJ' ht)] with q hq
      dsimp [D,G,Function.comp_def]
      rw [WhitneyBoundaryRealization.UpperArc.radial_real]
      exact (hshared' q hq).symm
    have hcommon := common_real_column_of_germ D G t hD hg.1 hcommonGerm
    have hDdata := actualHalfDiskTangentTarget_holds B t ht
    have hline :
        (mfderiv IPlane JFour D (t:ℂ)).range ⊓
          (mfderiv IPlane JFour G (t:ℂ)).range =
        ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) JFour A.arcs.leftExtension u 1) := by
      dsimp [D,G]
      rw [hDdata.1,hg.2.2,haxis]
      exact closedStationarySheetLineTarget_holds X r s O T Q S a b A γL γR E W hRich u hu
    exact three_columns_of_old_arc_line
      (mfderiv IPlane JFour D (t:ℂ)) (mfderiv IPlane JFour G (t:ℂ))
      (mfderiv 𝓘(ℝ,ℝ) JFour A.arcs.leftExtension u 1)
      hDdata.2 hg.2.1 hcommon hline

end Poincare4D.ActualOriginalNativeCleanColumns

#print axioms Poincare4D.ActualOriginalNativeCleanColumns.originalNativeCleanColumnsTarget_holds
