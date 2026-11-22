import ActualRetainedStableConsumer
import ActualWholeChildInterior

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CorrectedPresentation
open Set Topology Metric FiniteBranchingPlumbingTower PlacementContractR3
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryFinite (CompactHandle)
open ActualSignedRamifiedDesignBridge (unglued)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)

private theorem closure_unglued_eq_univ (q : ℕ) :
    closure (unglued q) = (Set.univ : Set (CompactHandle q)) := by
  let B := closedBall (0 : ℂ) (outerRadius q)
  let V := (Subtype.val : B → ℂ) ⁻¹' ball 0 (outerRadius q)
  have hV : closure V = univ := by
    rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
    have h : (Subtype.val : B → ℂ) '' V = ball 0 (outerRadius q) := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe]
      exact inter_eq_left.mpr ball_subset_closedBall
    rw [h, closure_ball _ (outerRadius_pos q).ne']
    ext x
    exact ⟨fun _ => mem_univ _, fun _ => x.property⟩
  have he : unglued q = V ×ˢ (univ : Set (closedBall (0 : ℂ) normalRadius)) := by
    ext x
    constructor
    · intro h
      exact ⟨mem_ball_zero_iff.mpr h,mem_univ _⟩
    · intro h
      exact mem_ball_zero_iff.mp h.1
  rw [he]
  rw [closure_prod_eq, hV, closure_univ, univ_prod_univ]

/-- Every point of the same original closed region is approached from its
relative interior, with no new chart or coordinate choices. -/
theorem original_region_subset_closure_interior (T : LevelTree) (n : ℕ)
    (v : Vertex T (n+1)) :
    definingRegion T n v ⊆ closure (interior (definingRegion T n v)) := by
  rintro _ ⟨p,rfl⟩
  have hp : p ∈ closure (unglued (T.kinkCount (n+1) v)) := by
    rw [closure_unglued_eq_univ]
    exact mem_univ _
  rw [definingRegion_interior_eq, openBase]
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  have hu : (nodeEmbedding T (n+1) v) ⁻¹' U ∈ 𝓝 p :=
    (nodeEmbedding T (n+1) v).continuous.continuousAt.preimage_mem_nhds hU
  obtain ⟨z,hz₁,hz₂⟩ := mem_closure_iff_nhds.mp hp _ hu
  exact ⟨nodeEmbedding T (n+1) v z,hz₁,⟨z,hz₂,rfl⟩⟩

variable {T : LevelTree} (D : SBDefiningData T)

theorem finitePoint_raw_of_stable (hregion : D.region = definingRegion T) (n : ℕ)
    (z : PlacementContractR3.Stage T n) (h : D.stableFinitePoint n z) :
    (D.finiteModel n z).val ∈ rawRetained D := by
  obtain ⟨y,hy,_⟩ := h
  apply (mem_retained_iff_raw D hregion _).mp
  change D.finitePoint n z ∈ D.Retained
  exact hy ▸ y.property

/-- Stable finite points are exactly the retained points outside the
whole closed next regions. This removes the new attaching seam from the
candidate transition domain while retaining the original root marking. -/
theorem actual_stableFinitePoint_iff (hregion : D.region = definingRegion T) (n : ℕ)
    (z : PlacementContractR3.Stage T n) :
    D.stableFinitePoint n z ↔ (D.finiteModel n z).val ∈ rawRetained D ∩ outsideLevel D n := by
  constructor
  · intro h
    refine ⟨finitePoint_raw_of_stable D hregion n z h, ?_⟩
    obtain ⟨y,hy,hi⟩ := h
    let x := (D.finiteModel n z).val
    by_contra! hn
    have hreg : x ∈ ⋃ v, definingRegion T n v := by
      change ¬ x ∈ outsideLevel D n at hn
      simpa only [outsideLevel, mem_compl_iff, not_not, hregion] using hn
    obtain ⟨v,hv⟩ := mem_iUnion.mp hreg
    let V : Set D.K := Subtype.val '' interior (D.retainedFiniteImage n)
    have hvopen : IsOpen V := (isOpen_retained D hregion).isOpenMap_subtype_val _ isOpen_interior
    have hxV : x ∈ D.q ⁻¹' V := ⟨y,hi,hy⟩
    obtain ⟨u,hu,hinside⟩ := mem_closure_iff_nhds.mp
      (original_region_subset_closure_interior T n v hv) _
      ((hvopen.preimage D.q.continuous).mem_nhds hxV)
    obtain ⟨y',hy',hqu⟩ := hu
    obtain ⟨z',hz'⟩ := interior_subset hy'
    have hulim : u ∉ D.limitSet := fun hl => y'.property (hqu.symm ▸ ⟨u,Or.inr hl,rfl⟩)
    have he := (quotient_singleton_off_limit D hregion hulim
      (D.finiteModel n z').val).mp (hz'.trans hqu)
    apply (D.finiteModel n z').property
    exact mem_iUnion.mpr ⟨v, by rw [he,hregion]; exact hinside⟩
  · rintro ⟨hraw,hout⟩
    let y : D.Retained := ⟨D.finitePoint n z, (mem_retained_iff_raw D hregion _).mpr hraw⟩
    refine ⟨y,rfl,?_⟩
    have ho : IsOpen (Subtype.val ⁻¹' (D.q '' outsideLevel D n) : Set D.Retained) :=
      (isOpen_quotient_outsideLevel D hregion n).preimage continuous_subtype_val
    exact interior_maximal (retained_open_part_subset_finiteImage D n) ho ⟨_,hout,rfl⟩

end Poincare4D.CorrectedPresentation
