import GPLRow3FaceClip

noncomputable section
set_option autoImplicit false

namespace Poincare4D.Thm51Rows34
open Set Metric Topology
open R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex)
open GlobalSelfPlumbing (normalRadius portRadius)
open ThreeStageMeridian (faceRadius)
open CassonDesignRealization.ArbitraryTree (nodeBlock isClosedEmbedding_nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (Index BlockSum Edge Generated
  blockPoint evaluation evaluation_eq_iff_generated)

private theorem resident_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsEmbedding f) {x : A} {V : Set A} (hV : IsOpen V) (hx : x ∈ V)
    (h : f x ∈ interior (range f)) : f x ∈ interior (f '' V) := by
  obtain ⟨U,hU,hUV⟩ := hf.isInducing.isOpen_iff.mp hV
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((hU.mem_nhds (show x ∈ f ⁻¹' U from hUV.symm ▸ hx)).inter
      (isOpen_interior.mem_nhds h)) ?_)
  rintro y ⟨hyU,hy⟩
  obtain ⟨p,rfl⟩ := interior_subset hy
  exact ⟨p,hUV ▸ (show p ∈ f ⁻¹' U from hyU),rfl⟩

/-- A marked face point missed by the actual incoming and outgoing seams has
a neighborhood in the finite complement read entirely by the inward strip. -/
theorem row3Rim_resident_of_misses_seams {Q : LevelTree} (a : PortIndex Q 1) (u w : S1)
    (hstage : blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
      (torusPatch (Q.sign 1 a.1 a.2) (u,w))) ∈ interior (range (blockIn Q 2 1 one_le_two a.1)))
    (hoff : FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
      (torusPatch (Q.sign 1 a.1 a.2) (u,w)) ∉ range (FiniteKinkPlumbing.outsideInclusion (Q.sign 1 a.1)))
    (hout : ∀ count j, FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
      (torusPatch (Q.sign 1 a.1 a.2) (u,w)) ∉
      range (CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 a.1) count j)) :
    row3InwardStripMap Q a (row3StripTorusPoint u w) ∈ interior (range (row3InwardStripMap Q a)) := by
  let l := FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
  let p := torusPatch (Q.sign 1 a.1 a.2) (u,w)
  let b := blockIn Q 2 1 one_le_two a.1
  have hin : l p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign 1 a.1)) := by
    rw [FiniteCorrectedOuterMark.range_correctedMark]
    rintro ⟨x,hx⟩
    exact hoff ⟨_,hx⟩
  have hl := resident_image (FiniteKinkPlumbing.isClosedEmbedding_localInclusion _ a.2).isEmbedding
    (row3FaceBand_open _) (row3Rim_in_faceBand _ u w) (row3LocalPatch_resident _ a.2 p hoff)
  have hb : IsEmbedding b := IsEmbedding.of_comp b.continuous continuous_subtype_val
    (isClosedEmbedding_nodeBlock Q 1 a.1).isEmbedding
  have hopen := resident_image hb isOpen_interior hl hstage
  have hsub : b '' interior (l '' row3FaceBand (Q.sign 1 a.1 a.2)) ⊆
      range (Subtype.val ∘ row3InwardStripMap Q a) := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,rfl⟩ := interior_subset hq
    exact row3FaceBand_in_strip Q a r hr
  let U := interior (b '' interior (l '' row3FaceBand (Q.sign 1 a.1 a.2)))
  have hU : IsOpen (Subtype.val ⁻¹' U : Set (Complement Q)) :=
    isOpen_interior.preimage continuous_subtype_val
  have hmem : row3InwardStripMap Q a (row3StripTorusPoint u w) ∈ (Subtype.val ⁻¹' U : Set (Complement Q)) := by
    change (row3InwardStripMap Q a (row3StripTorusPoint u w)).val ∈ U
    suffices hh : (row3InwardStripMap Q a (row3StripTorusPoint u w)).val = b (l p) by
      rwa [hh]
    change blockIn Q 2 1 one_le_two a.1 (l _) = _
    apply congrArg (fun y => b (l y))
    let e := KinkyPlumbing.closedPlumbingHomeomorph (Q.sign 1 a.1 a.2)
      (by norm_num : normalRadius ≤ portRadius)
    apply e.injective
    change e (e.symm _) = e p
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    exact (torusPatch_realization _ (u,w)).symm
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds hmem) (by
    rintro x hx
    obtain ⟨z,hz⟩ := hsub (interior_subset hx)
    exact ⟨z,Subtype.ext hz⟩))

end Poincare4D.Thm51Rows34
