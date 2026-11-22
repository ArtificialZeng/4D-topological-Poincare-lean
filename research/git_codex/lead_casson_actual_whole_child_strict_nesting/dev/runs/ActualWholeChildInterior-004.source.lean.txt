import ActualWholeChildNesting
import Poincare4D.FiniteKinkBoundaryAtlas

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open scoped Manifold

namespace Poincare4D.CassonDesignRealization.ArbitraryTree
open Set Metric Topology FiniteBranchingPlumbingTower
open ActualSignedRamifiedDesignBridge (unglued)
open FiniteKinkPorts (outerRadius OuterTorus)
open CoreFramedTubeBridge (explicitAttachMap explicitAttachMap_mem_boundary)

private theorem exists_positive_in_half_open {V : Set (EuclideanHalfSpace 4)} (hV : IsOpen V)
    {x : EuclideanHalfSpace 4} (hx : x ∈ V) :
    ∃ y ∈ V, 0 < y.val 0 := by
  let J := 𝓡∂ 4
  obtain ⟨O,hO,hEq⟩ := J.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp hV
  have hxO : J x ∈ O := by
    change x ∈ J ⁻¹' O
    rwa [hEq]
  obtain ⟨z,hzO,hzI⟩ := mem_closure_iff.mp
    (J.range_subset_closure_interior (mem_range_self x)) O hO hxO
  obtain ⟨y,rfl⟩ := interior_subset hzI
  refine ⟨y, ?_, ?_⟩
  · rw [← hEq]
    exact hzO
  · rw [interior_range_modelWithCornersEuclideanHalfSpace] at hzI
    exact hzI

/-- The literal physical boundary has empty interior in the finite block.
Use its actual half-space charts and the density of positive height. -/
theorem interior_finiteKinkBoundary_eq_empty {n : ℕ} (s : Fin n → Bool) :
    interior (FiniteKinkBoundary.boundarySet s) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  let U := interior (FiniteKinkBoundary.boundarySet s)
  let e := FiniteKinkBoundary.chosenChart s x
  have hsrc : x ∈ e.source := FiniteKinkBoundary.chosenChart_mem_source s x
  let V := e '' (U ∩ e.source)
  have hV : IsOpen V :=
    e.isOpen_image_of_subset_source (isOpen_interior.inter e.open_source) inter_subset_right
  obtain ⟨y,hy,hypos⟩ := exists_positive_in_half_open hV (mem_image_of_mem e ⟨hx,hsrc⟩)
  obtain ⟨p,⟨hpU,hpe⟩,rfl⟩ := hy
  exact hypos.ne' ((FiniteKinkBoundary.chosenChart_normal_zero_iff s x p hpe).mpr
    (interior_subset hpU))

/-- At every positive depth the open base is the whole relative interior.
The attached part pulls back to the actual physical boundary of the parent block. -/
theorem interior_region_succ (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)) :
    interior (region T (d+1) v) = openBase T (d+1) v := by
  apply Subset.antisymm ?_ (interior_maximal (openBase_subset_region T (d+1) v)
    (isOpen_openBase T (d+1) v))
  intro y hy
  obtain ⟨x,rfl⟩ := interior_subset hy
  by_cases hx : x ∈ unglued (T.kinkCount (d+1) v)
  · exact ⟨x,hx,rfl⟩
  · let q := T.kinkCount (d+1) v
    have hnorm : ‖(x.1 : ℂ)‖ = outerRadius q :=
      le_antisymm (mem_closedBall_zero_iff.mp x.1.property) (le_of_not_gt hx)
    let a : OuterTorus q := (⟨x.1.val,mem_sphere_zero_iff_norm.mpr hnorm⟩,x.2)
    let p := (T.children d v).1
    let k := (T.children d v).2
    let B := nodeBlock T d p
    let W := B ⁻¹' interior (region T (d+1) v)
    have hW : IsOpen W := isOpen_interior.preimage B.continuous
    have hWsub : W ⊆ FiniteKinkBoundary.boundarySet (T.sign d p) := by
      intro z hz
      obtain ⟨b,hb⟩ := (node_overlap T d v z).mp (interior_subset hz)
      change explicitAttachMap (T.sign d p) (fun _ => q) k b = z at hb
      exact hb ▸ explicitAttachMap_mem_boundary (T.sign d p) (fun _ => q) k b
    have hmem : explicitAttachMap (T.sign d p) (fun _ => q) k a ∈ W := by
      change B (explicitAttachMap (T.sign d p) (fun _ => q) k a) ∈ interior (region T (d+1) v)
      have ht : nodeEmbedding T (d+1) v x = B (explicitAttachMap (T.sign d p) (fun _ => q) k a) :=
        node_trace T d v a
      exact ht ▸ hy
    have hbad := interior_maximal hWsub hW hmem
    rw [interior_finiteKinkBoundary_eq_empty] at hbad
    exact False.elim (notMem_empty _ hbad)

theorem definingRegion_interior_eq (T : LevelTree) (n : ℕ) (v : Vertex T (n+1)) :
    interior (CorrectedPresentation.definingRegion T n v) = openBase T (n+1) v :=
  interior_region_succ T n v

end Poincare4D.CassonDesignRealization.ArbitraryTree
