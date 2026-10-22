import AssemblyGeometry
import ProtectedPreparationTarget
import ProtectedMixedTripleTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalMixedPositionAssembly
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open CollarFillingInsertion ActualNativeDualClearingNext ActualProtectedDiskReplacement
open NormalTubeParallelTransversality ActualWhitneyCircle ActualMixedTripleExclusion
open ActualOriginalCollarSheetIsolation ActualFixedSheetProtectedPreparation
open ActualProtectedMixedTripleExclusion ActualFixedSheetTransverseStep
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Exact original-data assembly. The only two explicit functional premises
are the named intermediate producer targets; no additional geometric premise
is added to the original target. They must be discharged before claiming the
unconditional original mixed-position producer. -/
theorem originalRelativeMixedPositionTarget_of_producers
    (hprep : fixedSheetProtectedPreparationTarget)
    (hexcl : protectedMixedTripleExclusionTarget) :
    originalRelativeMixedPositionTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hW f g hf hg harcs
  obtain ⟨G,hGo,hGf,_hGK,havoid⟩ := collarIsolationTarget_holds X r s O T Q S a b
    A gammaL gammaR E W F N B hW f g hf hg harcs
  obtain ⟨V₀,hV₀o,hV₀f,hVG,_hVcompact,hC,hCi,hU,hmove,hcontain⟩ :=
    prepare_original_mixed_region B G hGo hGf havoid
  let D : Set ℂ := planeCoordinates ⁻¹' lens
  let Cwork : Set ℂ := D \ V₀
  let Afront : Set ℂ := planeCoordinates ⁻¹' frontier lens
  let U : Set ℂ := (planeCoordinates ⁻¹' interior lens) \ closure V₀
  have hD : IsCompact D := compact_coordinate_preimage isCompact_lens
  have hCS : Cwork ⊆ D := fun _ hz => hz.1
  have hfront : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz => isClosed_lens.closure_eq ▸ hz.1)
  have hA : IsCompact Afront := compact_coordinate_preimage hfront
  have hAS : Afront ⊆ D := by
    intro z hz
    change planeCoordinates z ∈ lens
    exact isClosed_lens.closure_eq ▸ hz.1
  have hsmooth := normalSlice_smooth O T a
  obtain ⟨d,hd,hdr,hdi,hdt,hdn,hdb,hdrep,hdmix,_hdfin,_hdcomp,_hdsep⟩ :=
    hprep X B.beta (normalSlice O T a) B.smooth hsmooth D Cwork U Afront
      hD hC hCS hU hA hAS B.rank B.interior_target B.transverse B.no_triples
      B.boundary_clean (fun q hq => hmove q.1 hq.1.1 ⟨q.2,hq.2.symm⟩)
  have hmovetriples := original_replacement_mixed_triples_movable B G V₀ hVG havoid d hdb hdrep
  obtain ⟨β,hβ,hβr,hβi,hβt,hβn,hβb,hrep,_hβmix,hβnomix,hβfin,hβcomp,_hβunique⟩ :=
    hexcl X d (normalSlice O T a) hd hsmooth D Cwork Afront U
      hD hC hA hCS hAS hU hdr hdi hdt hdn hdb hdmix hmovetriples
  have hrel : RelativeReplacement B.beta β U := by
    simpa only [union_self] using relativeReplacement_trans B.smooth.continuous hdrep hrep
  have hpos : originalInteriorSheetPosition β (normalSlice O T a) := by
    refine ⟨hβfin.subset ?_,?_,?_⟩
    · intro q hq
      exact ⟨hcontain β hrel q hq,hq.2⟩
    · intro q hq he
      exact hβcomp q ⟨hcontain β hrel q hq,mem_univ _⟩ he
    · intro q hq z hz he
      exact unique_disk_preimage_at_fixed_sheet β (normalSlice O T a) D hβnomix
        q.1 (show planeCoordinates q.1 ∈ lens from interior_subset hq.1) q.2 hq.2 z hz he
  obtain ⟨V,Bnew,hBβ,hVo,hVf,hVB,hVBnew,hEq,hrelnew,_hVcl⟩ :=
    protected_disk_of_actual_replacement B V₀ hV₀o hV₀f β hβ hβr hβi hβt hβn hβb hrel
  refine ⟨V,Bnew,hVo,hVf,hVB,hVBnew,hEq,hrelnew,?_,Bnew.left,Bnew.right⟩
  simpa only [hBβ] using hpos

end Poincare4D.ActualOriginalMixedPositionAssembly
#print axioms Poincare4D.ActualOriginalMixedPositionAssembly.originalRelativeMixedPositionTarget_of_producers
