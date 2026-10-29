import OriginalPatchGeometryTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalPatchGluing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs ActualOriginalIsolatedMixedPlumbing
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalOpenWindows
open ActualOriginalTubeWindows ActualOriginalOpenNeighborhood
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  {D : ResidualTubePair cap g S C J} {B : ∀ i,BranchPacket D i} {H : SeparatedOriginalCollars D B}

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma cell_inverse_left (J : JointFinitePlumbing cap g S C) (j : JointIndex cap g S C)
    (z : X) (hz : z∈cellChartSource J j) : cellInverse J j (cellChart J j z)=z := by
  rcases j with p|q|q
  · exact (J.mixed.localData p).plumbing.normalForm.chart.toOpenPartialHomeomorph.left_inv hz
  · exact (J.capSelf.localData q).localData.plumbing.normalForm.chart.toOpenPartialHomeomorph.left_inv hz
  · exact (J.opposingSelf.localData q).localData.plumbing.normalForm.chart.toOpenPartialHomeomorph.left_inv hz

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma cell_inverse_right (J : JointFinitePlumbing cap g S C) (j : JointIndex cap g S C)
    (v : openPolydisk (cellRadius J j)) : cellChart J j (cellInverse J j v.val)=v.val := by
  rcases j with p|q|q
  · exact (J.mixed.localData p).plumbing.normalForm.chart.toOpenPartialHomeomorph.right_inv
      ((J.mixed.localData p).plumbing.closed_target (open_polydisk_subset_closed _ v.property))
  · exact (J.capSelf.localData q).localData.plumbing.normalForm.chart.toOpenPartialHomeomorph.right_inv
      ((J.capSelf.localData q).localData.plumbing.closed_target (open_polydisk_subset_closed _ v.property))
  · exact (J.opposingSelf.localData q).localData.plumbing.normalForm.chart.toOpenPartialHomeomorph.right_inv
      ((J.opposingSelf.localData q).localData.plumbing.closed_target (open_polydisk_subset_closed _ v.property))

lemma cell_inverse_eq_native {L : WindowLocalizedResidualTubes D B H}
    (N : PhysicalOpenNeighborhood D B H L) (j : JointIndex cap g S C)
    (v : openPolydisk (cellRadius J j)) :
    cellInverse J j v.val=((N.cells.toModel j).symm v).val := by
  let z := (N.cells.toModel j).symm v
  have hc : cellChart J j z.val=v.val := by
    rw [←N.cells.toModel_apply j z]
    exact congrArg Subtype.val ((N.cells.toModel j).apply_symm_apply v)
  have hs : z.val∈cellChartSource J j :=
    ((Set.ext_iff.mp (N.cells.interior_chart j) z.val).mp z.property).1
  calc
    cellInverse J j v.val=cellInverse J j (cellChart J j z.val) := congrArg _ hc.symm
    _=z.val := cell_inverse_left J j z.val hs

lemma cell_patch_embedding {L : WindowLocalizedResidualTubes D B H}
    (N : PhysicalOpenNeighborhood D B H L) (j : JointIndex cap g S C) :
    IsOpenEmbedding (fun v : openPolydisk (cellRadius J j) => cellInverse J j v.val) := by
  have heq : (fun v : openPolydisk (cellRadius J j) => cellInverse J j v.val)=
      (fun z : interior (jointCells J.mixed J.capSelf J.opposingSelf j) => z.val) ∘
        (N.cells.toModel j).symm := funext (cell_inverse_eq_native N j)
  rw [heq]
  exact isOpen_interior.isOpenEmbedding_subtypeVal.comp (N.cells.toModel j).symm.isOpenEmbedding

lemma cell_patch_range {L : WindowLocalizedResidualTubes D B H}
    (N : PhysicalOpenNeighborhood D B H L) (j : JointIndex cap g S C) :
    range (fun v : openPolydisk (cellRadius J j) => cellInverse J j v.val)=
      interior (jointCells J.mixed J.capSelf J.opposingSelf j) := by
  apply Subset.antisymm
  · rintro z ⟨v,rfl⟩
    change cellInverse J j v.val∈interior (jointCells J.mixed J.capSelf J.opposingSelf j)
    rw [cell_inverse_eq_native N j v]
    exact ((N.cells.toModel j).symm v).property
  · intro z hz
    let v := N.cells.toModel j ⟨z,hz⟩
    refine ⟨v,?_⟩
    change cellInverse J j v.val=z
    rw [cell_inverse_eq_native N j v]
    exact congrArg Subtype.val ((N.cells.toModel j).symm_apply_apply ⟨z,hz⟩)

lemma tube_patch_embedding (L : WindowLocalizedResidualTubes D B H) (t : Bool) :
    IsOpenEmbedding (fun u : tubeSource L t => tubeMap D t u.val) := by
  cases t
  · exact L.opposingRef.tube.open_embedding
  · exact L.capRef.tube.open_embedding

lemma tube_patch_range (L : WindowLocalizedResidualTubes D B H) (t : Bool) :
    range (fun u : tubeSource L t => tubeMap D t u.val)=tubeImage L t := by
  cases t <;> apply Subset.antisymm
  · rintro z ⟨u,rfl⟩; exact ⟨u.val,u.property,rfl⟩
  · rintro z ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩
  · rintro z ⟨u,rfl⟩; exact ⟨u.val,u.property,rfl⟩
  · rintro z ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩

lemma actual_patch_embedding {L : WindowLocalizedResidualTubes D B H}
    (N : PhysicalOpenNeighborhood D B H L) : ∀ i,
    IsOpenEmbedding (fun u : patchDomain L i => patchMap D i u.val) := by
  rintro (t|j)
  · exact tube_patch_embedding L t
  · exact cell_patch_embedding N j

lemma actual_patch_range {L : WindowLocalizedResidualTubes D B H}
    (N : PhysicalOpenNeighborhood D B H L) : ∀ i,
    range (fun u : patchDomain L i => patchMap D i u.val)=patchImage L i := by
  rintro (t|j)
  · exact tube_patch_range L t
  · exact cell_patch_range N j

lemma actual_patch_image_in {L : WindowLocalizedResidualTubes D B H}
    (N : PhysicalOpenNeighborhood D B H L) (p : PatchPoint L) : physical L p∈openPlumbingUnion L := by
  rcases p with ⟨(t|j),u⟩
  · have hm : tubeMap D t u.val∈tubeImage L t := by
      rw [←tube_patch_range L t]
      exact mem_range_self u
    cases t
    · exact Or.inl (Or.inr hm)
    · exact Or.inl (Or.inl hm)
  · apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    rw [←cell_patch_range N j]
    exact mem_range_self u

lemma actual_patch_onto {L : WindowLocalizedResidualTubes D B H}
    (N : PhysicalOpenNeighborhood D B H L) :
    ∀ z∈openPlumbingUnion L,∃ p : PatchPoint L,physical L p=z := by
  rintro z ((hc|hg)|hCell)
  · obtain ⟨u,hu,rfl⟩ := hc
    exact ⟨⟨Sum.inl true,⟨u,hu⟩⟩,rfl⟩
  · obtain ⟨u,hu,rfl⟩ := hg
    exact ⟨⟨Sum.inl false,⟨u,hu⟩⟩,rfl⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hCell
    have hRange : z∈range (fun v : openPolydisk (cellRadius J j) => cellInverse J j v.val) := by
      rw [cell_patch_range N j]
      exact hj
    obtain ⟨v,hv⟩ := hRange
    exact ⟨⟨Sum.inr j,v⟩,hv⟩

end Poincare4D.ActualOriginalPatchGluing
#print axioms Poincare4D.ActualOriginalPatchGluing.actual_patch_embedding
#print axioms Poincare4D.ActualOriginalPatchGluing.actual_patch_onto
