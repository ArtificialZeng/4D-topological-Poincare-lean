import H2KJointFrontier
import H2KDepthRank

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

theorem joint_y_carrier (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    ((jointLayout O B X).Yplus i).carrier = yCarrier O i := rfl

theorem joint_q_carrier (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    ((jointLayout O B X).Qplus i).carrier = qCarrier O i := rfl

/-- The same chosen box works for both actual carved pieces. The slab
components disappear from the read because the entire box is in the free band. -/
theorem joint_ridge_read (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (i : ℕ) (j : Bool × CutRole) (hn : 0 < cutIndex O i j.2) :
    let J := chosenBox O i j hn
    let d := fun x => (J.depths.cut x,ridgeDepth O i j.1 x)
    let f := fun p => (profileFor O i j J.radius_pos).change (1,p)
    ∀ x ∈ J.localBox.region,
      (x ∈ ((jointLayout O B X).Yplus i).carrier ↔ d x ∈ f '' yCutModel j.2) ∧
      (x ∈ ((jointLayout O B X).Qplus i).carrier ↔ d x ∈ f '' qCutModel j.2) := by
  dsimp only
  intro x hx
  let J := chosenBox O i j hn
  let C := chosenClearance O i j
  have hC : C ⊆ germRegion O i j := (chosenClearance_spec O i j).2.2
  have hxC : x ∈ C := J.source_within hx
  have hf := (germRegion_clear O i j (hC hxC)).1
  have hslab : x ∉ (Yslabs O i).carrier ∪ (Qslabs O i).carrier :=
    fun h => disjoint_left.1 (freeBand_off_slabs O i) hf h
  have hy (S : Set (W U)) :
      x ∈ (rawMotionAt O i).finish '' S ↔ x ∈ (J.motion hC).finish '' S := by
    calc
      x ∈ (rawMotionAt O i).finish '' S ↔
          x ∈ ((rawMotionAt O i).finish '' S) ∩ C := (and_iff_left hxC).symm
      _ ↔ x ∈ ((J.motion hC).finish '' S) ∩ C := by
        rw [rawMotionAt_image,rawPatch_of_positive O i j hn]
      _ ↔ _ := and_iff_left hxC
  have hr := J.motion_images hC hx
  rw [joint_y_carrier,joint_q_carrier]
  constructor
  · change (x ∈ (rawMotionAt O i).finish '' rawY O i ∪ (Yslabs O i).carrier) ↔ _
    rw [mem_union,or_iff_left (fun h => hslab (Or.inl h)),hy]
    exact hr.1
  · change (x ∈ (rawMotionAt O i).finish '' rawQ O i ∪ (Qslabs O i).carrier) ↔ _
    rw [mem_union,or_iff_left (fun h => hslab (Or.inr h)),hy]
    exact hr.2.1

/-- The atlas read includes the independent differentials on the whole
region, rather than just on the original zero set. -/
theorem joint_ridge_rank (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole)
    (hn : 0 < cutIndex O i j.2) :
    let J := chosenBox O i j hn
    ∀ x ∈ J.localBox.region,
      Surjective (mfderiv nativeModel ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,ℝ)))
        (fun y => (J.depths.cut y,ridgeDepth O i j.1 y)) x) := by
  dsimp only
  let J := chosenBox O i j hn
  intro x hx
  apply J.depth_rank
  rw [J.localBox.region_eq] at hx
  exact interior_subset hx.1

end Poincare4D.H2K
