import ActualRawOffLimitHomeomorph
import ActualSignedCoface

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualOffLimitStage
open Set Topology TopologicalSpace Function Metric
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open PlacementContractR3 (FullHandle)
open ActualStableStage (definingData)
open ActualSignedRamifiedDesignBridge
  (handleCoords isEmbedding_handleCoords mem_interior_range_transfer
    norm_lt_of_mem_interior_image mem_interior_image_handleCoords)
open FiniteKinkPorts (outerRadius)
open GlobalSelfPlumbing (normalRadius)

variable {T : LevelTree} (hT : NoTerminalVertices T)

/-- The Euclidean local locus of the entire actual quotient. -/
def actualEuclideanLocus : Set (definingData T hT).K :=
  {x | ∃ c : OpenPartialHomeomorph (ℂ × ℂ) (definingData T hT).K, x ∈ c.target}

theorem isOpen_actualEuclideanLocus : IsOpen (actualEuclideanLocus hT) := by
  have h : actualEuclideanLocus hT =
      ⋃ c : OpenPartialHomeomorph (ℂ × ℂ) (definingData T hT).K, c.target := by
    ext z
    exact mem_iUnion.symm
  rw [h]
  exact isOpen_iUnion fun c => c.open_target

theorem q_euclidean_requires_strict {x : FullHandle T} (hx : x ∈ rawOffLimit hT)
    (he : (definingData T hT).q x ∈ actualEuclideanLocus hT) :
    ‖(x.1 : ℂ)‖ < outerRadius (rootKinks T) ∧ ‖(x.2 : ℂ)‖ < normalRadius := by
  let D := definingData T hT
  obtain ⟨c,hc⟩ := he
  let X := {y : c.target | y.val ∈ offLimit hT}
  let u := c.symm.toHomeomorphSourceTarget
  let j : X → c.target := Subtype.val
  have hj : IsOpenEmbedding j :=
    ((isOpen_offLimit hT).preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
  let f : X → ℂ × ℂ := Subtype.val ∘ u ∘ j
  have hf : IsOpenEmbedding f :=
    (c.open_source.isOpenEmbedding_subtypeVal.comp u.isOpenEmbedding).comp hj
  let k : X → offLimit hT := fun y => ⟨y.val.val,y.property⟩
  have hk : IsEmbedding k := by
    apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    change IsEmbedding ((Subtype.val : c.target → D.K) ∘ j)
    exact IsEmbedding.subtypeVal.comp hj.isEmbedding
  let read : X → rawOffLimit hT := (rawOffLimitHomeomorph hT).symm ∘ k
  let g : X → ℂ × ℂ := handleCoords (rootKinks T) ∘ Subtype.val ∘ read
  have hg : IsEmbedding g := ((isEmbedding_handleCoords _).comp IsEmbedding.subtypeVal).comp
    ((rawOffLimitHomeomorph hT).symm.isEmbedding.comp hk)
  let y : X := ⟨⟨D.q x,hc⟩,(q_mem_offLimit_iff hT x).mpr hx⟩
  have hy : read y = ⟨x,hx⟩ := by
    apply (rawOffLimitHomeomorph hT).injective
    change (rawOffLimitHomeomorph hT) ((rawOffLimitHomeomorph hT).symm (k y)) = _
    exact ((rawOffLimitHomeomorph hT).apply_symm_apply (k y)).trans (Subtype.ext rfl)
  have hi : g y ∈ interior (range g) := mem_interior_range_transfer hf.isEmbedding hg
    (hf.isOpen_range.interior_eq.symm ▸ mem_range_self y)
  have hsub : range g ⊆ handleCoords (rootKinks T) '' (univ : Set (FullHandle T)) := by
    rintro _ ⟨w,rfl⟩
    exact ⟨(read w).val,mem_univ _,rfl⟩
  have hv := interior_mono hsub hi
  change handleCoords _ (read y).val ∈ _ at hv
  rw [hy] at hv
  exact norm_lt_of_mem_interior_image hv

/-- Every original strictly interior point off the limit has a Euclidean
chart into the literal quotient. -/
theorem q_euclidean_of_strict {x : FullHandle T} (hx : x ∈ rawOffLimit hT)
    (hb : ‖(x.1 : ℂ)‖ < outerRadius (rootKinks T)) (hn : ‖(x.2 : ℂ)‖ < normalRadius) :
    (definingData T hT).q x ∈ actualEuclideanLocus hT := by
  let D := definingData T hT
  let V : Set (FullHandle T) := rawOffLimit hT ∩
    {z | ‖(z.1 : ℂ)‖ < outerRadius (rootKinks T) ∧ ‖(z.2 : ℂ)‖ < normalRadius}
  have hV : IsOpen V := (isOpen_rawOffLimit hT).inter
    ((isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const))
  let y : V := ⟨x,hx,hb,hn⟩
  let : Nonempty V := ⟨y⟩
  let f : V → ℂ × ℂ := handleCoords (rootKinks T) ∘ Subtype.val
  have hfr : range f = handleCoords (rootKinks T) '' V := by
    rw [show f = handleCoords (rootKinks T) ∘ Subtype.val from rfl, range_comp, Subtype.range_coe]
  have hf : IsOpenEmbedding f := by
    refine ⟨(isEmbedding_handleCoords _).comp IsEmbedding.subtypeVal, ?_⟩
    rw [hfr]
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact mem_interior_iff_mem_nhds.mp
      (mem_interior_image_handleCoords hV hz hz.2.1 hz.2.2)
  let g : V → D.K := D.q ∘ Subtype.val
  have hg : IsOpenEmbedding g := by
    let incl : V → rawOffLimit hT := fun z => ⟨z.val,z.property.1⟩
    have hI : IsEmbedding incl := by
      apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
      change IsEmbedding (Subtype.val : V → FullHandle T)
      exact IsEmbedding.subtypeVal
    have hi : IsEmbedding g := (rawOffLimit_quotient_openEmbedding hT).isEmbedding.comp hI
    refine ⟨hi,?_⟩
    rw [show g = D.q ∘ Subtype.val from rfl, range_comp, Subtype.range_coe]
    exact isOpen_q_image_of_subset_rawOffLimit hT hV inter_subset_left
  let c := ((hf.toOpenPartialHomeomorph f).symm).trans (hg.toOpenPartialHomeomorph g)
  have hs : f y ∈ c.source := by
    simp [c, IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
  have he : (hf.toOpenPartialHomeomorph f).symm (f y) = y :=
    (hf.toOpenPartialHomeomorph f).left_inv (by simp [IsOpenEmbedding.toOpenPartialHomeomorph_source])
  have hm := c.map_source hs
  change g ((hf.toOpenPartialHomeomorph f).symm (f y)) ∈ c.target at hm
  rw [he] at hm
  exact ⟨c,hm⟩

/-- The literal original product boundary is exactly the intrinsic
non-Euclidean locus away from the collapsed ends. -/
theorem q_euclidean_iff_strict {x : FullHandle T} (hx : x ∈ rawOffLimit hT) :
    (definingData T hT).q x ∈ actualEuclideanLocus hT ↔
      ‖(x.1 : ℂ)‖ < outerRadius (rootKinks T) ∧ ‖(x.2 : ℂ)‖ < normalRadius :=
  ⟨q_euclidean_requires_strict hT hx, fun h => q_euclidean_of_strict hT hx h.1 h.2⟩

theorem q_offLimit_boundary_iff {x : FullHandle T} (hx : x ∈ rawOffLimit hT) :
    (definingData T hT).q x ∉ actualEuclideanLocus hT ↔
      x ∈ ActualSignedRamifiedDesignBridge.boundarySet (rootKinks T) := by
  rw [q_euclidean_iff_strict hT hx]
  change ¬ (‖(x.1 : ℂ)‖ < outerRadius (rootKinks T) ∧ ‖(x.2 : ℂ)‖ < normalRadius) ↔
    ‖(x.1 : ℂ)‖ = outerRadius (rootKinks T) ∨ ‖(x.2 : ℂ)‖ = normalRadius
  have hb := mem_closedBall_zero_iff.mp x.1.property
  have hn := mem_closedBall_zero_iff.mp x.2.property
  simp only [not_and_or, not_lt]
  exact or_congr ⟨le_antisymm hb, fun h => h.ge⟩ ⟨le_antisymm hn, fun h => h.ge⟩

end Poincare4D.ActualOffLimitStage
