import H2KJointLayout
import H2KFrontierBase
import H2KMotionTopology
import H2KCropCover

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem yRaw_frontier_marked (O : AnchoredOutput seed) (i : ℕ) :
    frontier (ySpec O i).rawMarking.carrier ⊆ (ySpec O i).rawMarking.boundary := by
  let S := ySpec O i
  apply (frontier_rawShell_covered O i .first .middle
    (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le)
    (tail_shell_compact O _ _) rfl S.lowerEnd).trans
  refine S.boundary_cover ?_ ?_
  · apply S.lowCrop_cover
    intro C D hC x hx h
    exact ((rawYQZ_read D hC hx).1.1 h).2
  · apply S.highCrop_cover
    intro C D hC x hx h
    exact ((rawYQZ_read D hC hx).1.1 h).2

theorem qRaw_frontier_marked (O : AnchoredOutput seed) (i : ℕ) :
    frontier (qSpec O i).rawMarking.carrier ⊆ (qSpec O i).rawMarking.boundary := by
  let S := qSpec O i
  apply (frontier_rawShell_covered O i .middle .finish
    (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le)
    (tail_shell_compact O _ _) rfl S.lowerEnd).trans
  refine S.boundary_cover ?_ ?_
  · apply S.lowCrop_cover
    intro C D hC x hx h
    exact ((rawYQZ_read D hC hx).2.1.1 h).2
  · apply S.highCrop_cover
    intro C D hC x hx h
    exact ((rawYQZ_read D hC hx).2.1.1 h).2

theorem union_frontier_marked {A B : RelTriad U} (hd : Disjoint A.carrier B.carrier)
    (hA : frontier A.carrier ⊆ A.boundary) (hB : frontier B.carrier ⊆ B.boundary) :
    frontier (disjointTriadUnion A B hd).carrier ⊆ (disjointTriadUnion A B hd).boundary :=
  (frontier_union_subset _ _).trans (union_subset_union
    (inter_subset_left.trans hA) (inter_subset_right.trans hB))

private theorem frontier_image_in_mark {O : AnchoredOutput seed} {i : ℕ}
    (D : RelTriad U) (hD : frontier D.carrier ⊆ D.boundary) :
    frontier (markImage (rawMotionAt O i) D).carrier ⊆ (markImage (rawMotionAt O i) D).boundary := by
  let M := rawMotionAt O i
  have hop : IsOpenMap M.finish := rawMotionAt_open O i 1
  intro x hx
  have hc : x ∈ (markImage M D).carrier := (markImage M D).compact.isClosed.frontier_subset hx
  obtain ⟨y,hy,rfl⟩ := hc
  apply mem_image_of_mem
  apply hD
  refine ⟨subset_closure hy,?_⟩
  intro hi
  have hh : M.finish y ∈ interior (M.finish '' D.carrier) :=
    (interior_maximal (image_mono interior_subset) (hop _ isOpen_interior))
      (mem_image_of_mem _ hi)
  exact hx.2 hh

theorem joint_frontier_marked (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    frontier ((jointLayout O B X).Yplus i).carrier ⊆ ((jointLayout O B X).Yplus i).boundary ∧
      frontier ((jointLayout O B X).Qplus i).carrier ⊆ ((jointLayout O B X).Qplus i).boundary := by
  constructor
  · exact union_frontier_marked _ (frontier_image_in_mark _ (yRaw_frontier_marked O i))
      (union_frontier_marked _ (frontier_slab_marked O i .yAway) (frontier_slab_marked O i .yToward))
  · exact union_frontier_marked _ (frontier_image_in_mark _ (qRaw_frontier_marked O i))
      (union_frontier_marked _ (frontier_slab_marked O i .qAway) (frontier_slab_marked O i .qToward))

/-- The topological conclusion of frozen A3 now holds for the fixed
layout. Producing its rounded inputs remains a separate task. -/
theorem a3_on_joint_with_inputs (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (Y : ∀ i, RoundedInput ((jointLayout O B X).Yplus i))
    (Q : ∀ i, RoundedInput ((jointLayout O B X).Qplus i)) :
    A3Target (jointLayout O B X) Y Q :=
  joint_frontier_marked O B X

end Poincare4D.H2K
