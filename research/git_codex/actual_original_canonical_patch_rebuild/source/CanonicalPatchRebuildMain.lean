import CanonicalRelocalizationCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalPatchRebuild
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual ActualOriginalJointWholeSource
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalOpenWindows ActualOriginalTubeWindows ActualOriginalOpenNeighborhood
open ActualOriginalPatchGluing ActualOriginalSourceGraph ActualCanonicalResidualTubes

/-- Reuse the existing genuine topology producers on the EXACT newly normalized
localized tubes. The new quotient embeds openly in the old quotient, preserving
EVERY original source parameter. No global deformation-retraction claim. -/
theorem canonicalPatchRebuildTarget_holds : canonicalPatchRebuildTarget := by
  intro X _ _ _ _ cap g r J D B H W L N G R K hWhole hSource
  obtain ⟨Ln,hc,hg⟩ := canonical_localized_exists D B H W L N G R K hSource
  obtain ⟨Nn⟩ := openPlumbingNeighborhoodTarget_holds _ cap g _ _ J D B H Ln hWhole
  obtain ⟨Gn⟩ := markedPatchGluingTarget_holds _ cap g _ _ J D B H Ln Nn
  obtain ⟨Rn⟩ := sourceImageRealizationTarget_holds _ cap g _ _ J D B H Ln Nn Gn
    (isCompact_closedBall (0:ℂ) 1) (isCompact_closedBall (0:ℂ) r)
    (family_zero_continuousOn D.capFamily) (family_zero_continuousOn D.opposingFamily)
  have hU : openPlumbingUnion Ln⊆openPlumbingUnion L := by
    rintro x ((hx|hx)|hx)
    · rw [hc] at hx
      exact Or.inl (Or.inl (K.capNormalized.refinement.image_old hx))
    · rw [hg] at hx
      exact Or.inl (Or.inr (K.opposingNormalized.refinement.image_old hx))
    · exact Or.inr hx
  have hi : IsOpenEmbedding (Set.inclusion hU) :=
    IsOpenEmbedding.of_comp (Set.inclusion hU) N.ambient_open.isOpenEmbedding_subtypeVal
      Nn.ambient_open.isOpenEmbedding_subtypeVal
  let toOld : PatchQuotient Ln → PatchQuotient L := fun p =>
    G.toPhysical.symm (Set.inclusion hU (Gn.toPhysical p))
  have he : IsOpenEmbedding toOld :=
    G.toPhysical.symm.isOpenEmbedding.comp (hi.comp Gn.toPhysical.isOpenEmbedding)
  have hv : ∀ p,(G.toPhysical (toOld p)).val=(Gn.toPhysical p).val := fun _ =>
    congrArg Subtype.val (G.toPhysical.apply_symm_apply _)
  refine ⟨{
    localized := Ln
    cap_tube_eq := hc
    opposing_tube_eq := hg
    neighborhood := Nn
    gluing := Gn
    realization := Rn
    union_old := hU
    toOld := toOld
    open_embedding := he
    physical := hv
    source_mark := ?_
  }⟩
  intro p
  apply G.toPhysical.injective
  apply Subtype.ext
  rw [hv]
  exact (Rn.physical_mk p).trans (R.physical_mk p).symm

end Poincare4D.ActualCanonicalPatchRebuild
#print axioms Poincare4D.ActualCanonicalPatchRebuild.canonicalPatchRebuildTarget_holds
