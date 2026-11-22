import H2KMarkSlabComponents
import H2KJointSeeds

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

private theorem wall_midpoint (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    (h : (frontier (baseFor O i j)).Nonempty) :
    ∃ x ∈ (slabTriad O i j).carrier,
      MarkSlabWallPoint O i j x ∧ slabHeight O i j x = 1/2 := by
  obtain ⟨p,hp⟩ := h
  let d := shortDepth O i
  have hd : 0 < (d:ℝ) := shortDepth_pos O i
  have hd' : (d:ℝ) < 2 := mark_slab_depth_lt_two O i
  let a : WidthTwo := ⟨(d:ℝ)/2,by constructor <;> linarith⟩
  have ha : a ∈ Icc collarZero d := ⟨a.property.1,(half_lt_self hd).le⟩
  have hb := (baseFor_compact O i j).isClosed.frontier_subset hp
  let x := (boundaryCollar U).map (p,a)
  refine ⟨x,mem_image_of_mem _ ⟨hb,ha⟩,⟨p,hp,a,ha,rfl⟩,?_⟩
  rw [slabHeight_read O i j hb]
  change (d:ℝ)/2/(d:ℝ) = 1/2
  field_simp

/-- The remaining wall-chart obligation exists on both real carriers.
The residents have vertical coordinate one half on their own slabs. -/
theorem joint_slab_wall_residents (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    (∃ x : ((jointLayout O B X).Yplus i).carrier,
      MarkSlabWallPoint O i .yToward x.val ∧ slabHeight O i .yToward x.val = 1/2) ∧
    (∃ x : ((jointLayout O B X).Qplus i).carrier,
      MarkSlabWallPoint O i .qAway x.val ∧ slabHeight O i .qAway x.val = 1/2) := by
  let D := designedFit O i
  have hm := Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 i).1
  obtain ⟨x,hx,hw,hh⟩ := wall_midpoint O i .yToward
    (upperPatch_frontier D.toFittedPatches hm D.yToward_compact D.yToward_interior D.yToward_side
      (fun _ h => Or.inl (Or.inl h)))
  obtain ⟨y,hy,hw',hh'⟩ := wall_midpoint O i .qAway
    (upperPatch_frontier D.toFittedPatches hm D.qAway_compact D.qAway_interior D.qAway_side
      (fun _ h => Or.inl (Or.inr h)))
  exact ⟨⟨⟨x,Or.inr (Or.inr hx)⟩,hw,hh⟩,⟨⟨y,Or.inr (Or.inl hy)⟩,hw',hh'⟩⟩

end Poincare4D.H2K
