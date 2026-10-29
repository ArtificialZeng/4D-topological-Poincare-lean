import SourceImageRealizationTarget
import SourceImageTopologyCore
import OriginalSourceParametersCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSourceGraph
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalOpenWindows ActualOriginalTubeWindows ActualOriginalOpenNeighborhood ActualOriginalPatchGluing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  {D : ResidualTubePair cap g S C J} {B : ∀ i,BranchPacket D i} {H : SeparatedOriginalCollars D B}
  {L : WindowLocalizedResidualTubes D B H} {N : PhysicalOpenNeighborhood D B H L}

/-- SAME source-image map, SAME physical neighborhood and SAME marked graph
Homeomorph. No reselected cap/g or quotient representative. -/
def sourceInPatch (G : MarkedPatchGluing D B H L N)
    (hS : IsCompact S) (hC : IsCompact C) (hc : ContinuousOn cap S) (hg : ContinuousOn g C)
    (q : SourceQuotient J) : PatchQuotient L :=
  G.toPhysical.symm ⟨(sourceImageHomeomorph J hS hC hc hg q).val,
    N.image_covered (sourceImageHomeomorph J hS hC hc hg q).property⟩

lemma sourceInPatch_physical (G : MarkedPatchGluing D B H L N)
    (hS : IsCompact S) (hC : IsCompact C) (hc : ContinuousOn cap S) (hg : ContinuousOn g C)
    (q : SourceQuotient J) :
    (G.toPhysical (sourceInPatch G hS hC hc hg q)).val=(sourceImageHomeomorph J hS hC hc hg q).val :=
  congrArg Subtype.val (G.toPhysical.apply_symm_apply _)

lemma sourceInPatch_mk (G : MarkedPatchGluing D B H L N)
    (hS : IsCompact S) (hC : IsCompact C) (hc : ContinuousOn cap S) (hg : ContinuousOn g C)
    (p : SourceSum S C) :
    (G.toPhysical (sourceInPatch G hS hC hc hg (Quotient.mk (sourceSetoid J) p))).val=sourceEval cap g p :=
  (sourceInPatch_physical G hS hC hc hg _).trans (sourceImageHomeomorph_mk J hS hC hc hg p)

lemma sourceInPatch_continuous (G : MarkedPatchGluing D B H L N)
    (hS : IsCompact S) (hC : IsCompact C) (hc : ContinuousOn cap S) (hg : ContinuousOn g C) :
    Continuous (sourceInPatch G hS hC hc hg) :=
  G.toPhysical.symm.continuous.comp ((sourceImageHomeomorph J hS hC hc hg).continuous.subtype_val.subtype_mk _)

lemma sourceInPatch_injective (G : MarkedPatchGluing D B H L N)
    (hS : IsCompact S) (hC : IsCompact C) (hc : ContinuousOn cap S) (hg : ContinuousOn g C) :
    Injective (sourceInPatch G hS hC hc hg) := by
  intro q r heq
  apply (sourceImageHomeomorph J hS hC hc hg).injective
  apply Subtype.ext
  exact (sourceInPatch_physical G hS hC hc hg q).symm.trans
    ((congrArg (fun p => (G.toPhysical p).val) heq).trans (sourceInPatch_physical G hS hC hc hg r))

lemma sourceInPatch_closedEmbedding (G : MarkedPatchGluing D B H L N)
    (hS : IsCompact S) (hC : IsCompact C) (hc : ContinuousOn cap S) (hg : ContinuousOn g C) :
    IsClosedEmbedding (sourceInPatch G hS hC hc hg) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : T2Space (PatchQuotient L) := G.toPhysical.isEmbedding.t2Space
  exact (sourceInPatch_continuous G hS hC hc hg).isClosedEmbedding
    (sourceInPatch_injective G hS hC hc hg)

lemma sourceInPatch_range (G : MarkedPatchGluing D B H L N)
    (hS : IsCompact S) (hC : IsCompact C) (hc : ContinuousOn cap S) (hg : ContinuousOn g C) :
    range (sourceInPatch G hS hC hc hg)=
      {p : PatchQuotient L | (G.toPhysical p).val∈sourceImage cap g S C} := by
  apply Subset.antisymm
  · rintro p ⟨q,rfl⟩
    change (G.toPhysical (sourceInPatch G hS hC hc hg q)).val∈sourceImage cap g S C
    rw [sourceInPatch_physical G hS hC hc hg q]
    exact (sourceImageHomeomorph J hS hC hc hg q).property
  · intro p hp
    let z : sourceImage cap g S C := ⟨(G.toPhysical p).val,hp⟩
    let q := (sourceImageHomeomorph J hS hC hc hg).symm z
    refine ⟨q,?_⟩
    apply G.toPhysical.injective
    apply Subtype.ext
    exact (sourceInPatch_physical G hS hC hc hg q).trans
      (congrArg Subtype.val ((sourceImageHomeomorph J hS hC hc hg).apply_symm_apply z))

lemma source_cap_zero_agreement (G : MarkedPatchGluing D B H L N)
    (hS : IsCompact S) (hC : IsCompact C) (hc : ContinuousOn cap S) (hg : ContinuousOn g C)
    (z : capResidual J) :
    sourceInPatch G hS hC hc hg (Quotient.mk (sourceSetoid J) (capResidualSource J z))=
      Quotient.mk (glueSetoid L) (capZeroPoint L z) := by
  apply G.toPhysical.injective
  apply Subtype.ext
  exact (sourceInPatch_mk G hS hC hc hg _).trans (G.cap_zero_mark z).symm

lemma source_opposing_zero_agreement (G : MarkedPatchGluing D B H L N)
    (hS : IsCompact S) (hC : IsCompact C) (hc : ContinuousOn cap S) (hg : ContinuousOn g C)
    (z : opposingResidual J) :
    sourceInPatch G hS hC hc hg (Quotient.mk (sourceSetoid J) (opposingResidualSource J z))=
      Quotient.mk (glueSetoid L) (opposingZeroPoint L z) := by
  apply G.toPhysical.injective
  apply Subtype.ext
  exact (sourceInPatch_mk G hS hC hc hg _).trans (G.opposing_zero_mark z).symm

lemma source_foot_agreement (G : MarkedPatchGluing D B H L N)
    (hS : IsCompact S) (hC : IsCompact C) (hc : ContinuousOn cap S) (hg : ContinuousOn g C) :
    ∀ i (z : ℂ),z∈ball (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius →
      ∃ hs : z∈(if branchIsCap i then S else C),∃ v : openPolydisk (cellRadius J i.1),
        v.val=(if i.2 then (0,z-(branchBundle D i (B i)).center) else (z-(branchBundle D i (B i)).center,0)) ∧
        sourceInPatch G hS hC hc hg (Quotient.mk (sourceSetoid J) (sourceAt S C (branchIsCap i) z hs))=
          Quotient.mk (glueSetoid L) (⟨Sum.inr i.1,v⟩ : PatchPoint L) := by
  intro i z hz
  have hs := original_source_foot_mem D B i z hz
  obtain ⟨v,hv,hMark⟩ := G.foot_axis_mark i z hz
  refine ⟨hs,v,hv,?_⟩
  apply G.toPhysical.injective
  apply Subtype.ext
  exact (sourceInPatch_mk G hS hC hc hg _).trans
    ((sourceAt_branch_eval D B i z hs).trans hMark.symm)

theorem sourceImageRealizationTarget_holds : sourceImageRealizationTarget := by
  intro X _ _ _ _ cap g S C J D B H L N G hS hC hc hg
  obtain ⟨A⟩ := originalSourceGraphTarget_holds _ cap g S C J
  exact ⟨{
    graph := A
    sources_compact := source_sum_compact hS hC
    quotient_compact := source_quotient_compact J hS hC
    image_compact := source_image_compact hS hC hc hg
    toImage := sourceImageHomeomorph J hS hC hc hg
    toImage_mk := sourceImageHomeomorph_mk J hS hC hc hg
    toPatch := sourceInPatch G hS hC hc hg
    closed_embedding := sourceInPatch_closedEmbedding G hS hC hc hg
    patch_range := sourceInPatch_range G hS hC hc hg
    physical_mk := sourceInPatch_mk G hS hC hc hg
    cap_zero_agreement := source_cap_zero_agreement G hS hC hc hg
    opposing_zero_agreement := source_opposing_zero_agreement G hS hC hc hg
    foot_agreement := source_foot_agreement G hS hC hc hg }⟩

end Poincare4D.ActualOriginalSourceGraph
#print axioms Poincare4D.ActualOriginalSourceGraph.sourceImageRealizationTarget_holds
