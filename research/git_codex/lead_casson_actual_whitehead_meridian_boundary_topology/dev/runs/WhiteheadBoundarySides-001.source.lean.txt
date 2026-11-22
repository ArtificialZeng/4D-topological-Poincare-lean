import WhiteheadBoundaryJordan

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Topology Schoenflies
open ActualSignedRamifiedDesignBridge (Parameters)

variable {d : C(Disk, Parameters)} {c : BoundaryBicollar d} (a : EdgeCollarLift c)

def planarBand : Set Plane := range (planarCollar a)

def planarSide (b : Bool) : Set Plane :=
  range (fun q : DiskEdge × sideTime b => planarCollar a (q.1,timeInCollar b q.2))

theorem planarBand_isOpen : IsOpen (planarBand a) :=
  (planarCollar_isOpenEmbedding a).isOpen_range

theorem planarSide_isPathConnected (b : Bool) : IsPathConnected (planarSide a b) := by
  let : PathConnectedSpace DiskEdge := edgeCircle.symm.pathConnectedSpace
  let := sideTime_contractible b
  exact isPathConnected_range ((planarCollar_isOpenEmbedding a).continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))

theorem planarSide_misses_curve (b : Bool) : planarSide a b ⊆ (planarCurve a)ᶜ := by
  rintro x ⟨q,rfl⟩ ⟨z,hz⟩
  have ht := congrArg Prod.snd ((planarCollar_isOpenEmbedding a).injective hz)
  exact timeInCollar_ne_middle b q.2 ht.symm

theorem planarBand_split {x : Plane} (hx : x ∈ planarBand a) (hn : x ∉ planarCurve a) :
    ∃ b, x ∈ planarSide a b := by
  obtain ⟨⟨z,t⟩,rfl⟩ := hx
  have ht : t ≠ middle := fun h => hn ⟨z,by rw [h]; rfl⟩
  have h0 : (t : ℝ) ≠ 0 := fun h => ht (Subtype.ext h)
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · exact ⟨false,(z,⟨t,t.property.1,hneg⟩),rfl⟩
  · exact ⟨true,(z,⟨t,hpos,t.property.2⟩),rfl⟩

theorem planarSide_is_on_one_Jordan_side (b : Bool) :
    planarSide a b ⊆ inside (planarCurve a) ∨ planarSide a b ⊆ outside (planarCurve a) := by
  have hcover : planarSide a b ⊆ inside (planarCurve a) ∪ outside (planarCurve a) := by
    rw [inside_union_outside]
    exact planarSide_misses_curve a b
  exact (planarSide_isPathConnected a b).isConnected.isPreconnected.subset_or_subset
    (centre_separator a).isOpen_inside (centre_separator a).isOpen_outside disjoint_inside_outside hcover

/-- The two halves of the same lifted bicollar label opposite sides of the
central Jordan curve. Both sides occur in every open chart at the centre. -/
theorem planarSides_label :
    ∃ b, planarSide a b ⊆ inside (planarCurve a) ∧
      planarSide a (!b) ⊆ outside (planarCurve a) := by
  let z : DiskEdge := ⟨boundaryPoint,boundaryPoint_onBoundary⟩
  let p := planarCentre a z
  have hp : p ∈ planarCurve a := mem_range_self z
  have hpB : p ∈ planarBand a := mem_range_self (z,middle)
  have hpc : planarBand a ∈ 𝓝 p := (planarBand_isOpen a).mem_nhds hpB
  have hi : p ∈ closure (inside (planarCurve a)) := by
    rw [(IsRegionOf.inside _).closure_eq (centre_separator a)]
    exact Or.inr hp
  have ho : p ∈ closure (outside (planarCurve a)) := by
    rw [(IsRegionOf.outside _).closure_eq (centre_separator a)]
    exact Or.inr hp
  obtain ⟨x,hxB,hxi⟩ := mem_closure_iff_nhds.mp hi _ hpc
  obtain ⟨y,hyB,hyo⟩ := mem_closure_iff_nhds.mp ho _ hpc
  obtain ⟨b,hxb⟩ := planarBand_split a hxB (inside_subset_compl hxi)
  obtain ⟨k,hyk⟩ := planarBand_split a hyB (outside_subset_compl hyo)
  have hb := (planarSide_is_on_one_Jordan_side a b).resolve_right
    (fun h => disjoint_left.mp disjoint_inside_outside hxi (h hxb))
  have hk := (planarSide_is_on_one_Jordan_side a k).resolve_left
    (fun h => disjoint_left.mp disjoint_inside_outside (h hyk) hyo)
  have hne : b ≠ k := by
    intro he
    subst k
    exact disjoint_left.mp disjoint_inside_outside hxi (hk hxb)
  have he : k = !b := by cases b <;> cases k <;> simp_all
  exact ⟨b,hb,he ▸ hk⟩

theorem planarProjection_side (b : Bool) (x : PuncturedPlane) (hx : x.val ∈ planarSide a b) :
    planeProjection x ∈ range (edgeSide c b) := by
  obtain ⟨q,hq⟩ := hx
  refine ⟨q,?_⟩
  have h := congrArg planeProjection (Subtype.ext hq :
    (⟨planarCollar a (q.1,timeInCollar b q.2),(planePolar (a.lift _)).property⟩ : PuncturedPlane) = x)
  exact (planeProjection_collar a _).symm.trans h

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
