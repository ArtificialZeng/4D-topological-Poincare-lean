import GraphPatchRelationCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalPatchGluing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalOpenWindows
open ActualOriginalTubeWindows ActualOriginalOpenNeighborhood
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  {D : ResidualTubePair cap g S C J} {B : ∀ i,BranchPacket D i} {H : SeparatedOriginalCollars D B}
  {L : WindowLocalizedResidualTubes D B H}

def physicalInto (N : PhysicalOpenNeighborhood D B H L) (p : PatchPoint L) : openPlumbingUnion L :=
  ⟨physical L p,actual_patch_image_in N p⟩

lemma physical_continuous (N : PhysicalOpenNeighborhood D B H L) : Continuous (physical L) :=
  continuous_sigma (fun i => (actual_patch_embedding N i).continuous)

lemma physical_open (N : PhysicalOpenNeighborhood D B H L) : IsOpenMap (physical L) :=
  isOpenMap_sigma.mpr (fun i => (actual_patch_embedding N i).isOpenMap)

lemma physicalInto_continuous (N : PhysicalOpenNeighborhood D B H L) : Continuous (physicalInto N) :=
  (physical_continuous N).subtype_mk _

lemma physicalInto_open (N : PhysicalOpenNeighborhood D B H L) : IsOpenMap (physicalInto N) :=
  (physical_open N).subtype_mk _

/-- Descent uses the PROVED generated-graph relation, with actual quotient
topology inherited from the disjoint native parameter patches. -/
def quotientPhysical (N : PhysicalOpenNeighborhood D B H L) : PatchQuotient L → openPlumbingUnion L :=
  Quotient.lift (physicalInto N) (fun _p _q h => Subtype.ext (generated_physical N h))

lemma quotientPhysical_mk (N : PhysicalOpenNeighborhood D B H L) (p : PatchPoint L) :
    (quotientPhysical N (Quotient.mk (glueSetoid L) p)).val=physical L p := rfl

lemma quotientPhysical_continuous (N : PhysicalOpenNeighborhood D B H L) : Continuous (quotientPhysical N) :=
  (physicalInto_continuous N).quotient_lift _

lemma quotientPhysical_injective (N : PhysicalOpenNeighborhood D B H L) : Injective (quotientPhysical N) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro p q heq
  exact Quotient.sound (physical_generated N (congrArg Subtype.val heq))

lemma quotientPhysical_surjective (N : PhysicalOpenNeighborhood D B H L) : Surjective (quotientPhysical N) := by
  intro z
  obtain ⟨p,hp⟩ := actual_patch_onto N z.val z.property
  exact ⟨Quotient.mk (glueSetoid L) p,Subtype.ext hp⟩

lemma quotientPhysical_open (N : PhysicalOpenNeighborhood D B H L) : IsOpenMap (quotientPhysical N) := by
  intro V hV
  have heq : quotientPhysical N '' V=
      physicalInto N '' ((Quotient.mk (glueSetoid L)) ⁻¹' V) := by
    apply Subset.antisymm
    · rintro z ⟨q,hq,rfl⟩
      obtain ⟨p,rfl⟩ := Quotient.exists_rep q
      exact ⟨p,hq,rfl⟩
    · rintro z ⟨p,hp,rfl⟩
      exact ⟨Quotient.mk (glueSetoid L) p,hp,rfl⟩
  rw [heq]
  exact physicalInto_open N _ (hV.preimage continuous_quotient_mk')

/-- The genuine graph quotient-to-physical-neighborhood Homeomorph: open,
continuous and bijective by real patch geometry, not a set equivalence alone. -/
def nativeGraphHomeomorph (N : PhysicalOpenNeighborhood D B H L) : PatchQuotient L ≃ₜ openPlumbingUnion L :=
  (Equiv.ofBijective (quotientPhysical N) ⟨quotientPhysical_injective N,quotientPhysical_surjective N⟩).toHomeomorphOfContinuousOpen (quotientPhysical_continuous N) (quotientPhysical_open N)

lemma nativeGraphHomeomorph_mk (N : PhysicalOpenNeighborhood D B H L) (p : PatchPoint L) :
    (nativeGraphHomeomorph N (Quotient.mk (glueSetoid L) p)).val=physical L p := rfl

lemma native_quotient_patch_embedding (N : PhysicalOpenNeighborhood D B H L)
    (i : PatchIndex cap g S C) : IsOpenEmbedding
    (fun u : patchDomain L i => Quotient.mk (glueSetoid L) (⟨i,u⟩ : PatchPoint L)) := by
  let f : patchDomain L i → openPlumbingUnion L := fun u => physicalInto N ⟨i,u⟩
  have hf : IsOpenEmbedding f := IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((actual_patch_embedding N i).continuous.subtype_mk _)
    (fun u v h => (actual_patch_embedding N i).injective (congrArg Subtype.val h))
    ((actual_patch_embedding N i).isOpenMap.subtype_mk _)
  have heq : (fun u : patchDomain L i => Quotient.mk (glueSetoid L) (⟨i,u⟩ : PatchPoint L))=
      (nativeGraphHomeomorph N).symm ∘ f := by
    funext u
    apply (nativeGraphHomeomorph N).injective
    exact ((nativeGraphHomeomorph N).apply_symm_apply (f u)).symm
  rw [heq]
  exact (nativeGraphHomeomorph N).symm.isOpenEmbedding.comp hf

end Poincare4D.ActualOriginalPatchGluing
#print axioms Poincare4D.ActualOriginalPatchGluing.nativeGraphHomeomorph
#print axioms Poincare4D.ActualOriginalPatchGluing.native_quotient_patch_embedding
