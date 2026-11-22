import H2KMarkSlabMiddle
import H2KMarkChamberCharts

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem mark_slab_germ (O : AnchoredOutput seed) (i : ℕ)
    {j k : SlabRole} (hjk : j ≠ k) {S : Set (W U)} (hS : IsCompact S)
    (hfree : S ⊆ freeBand O i) {x : W U} (hx : x ∈ (slabTriad O i j).carrier) :
    ∀ᶠ y in 𝓝 x, y ∈ S ∪ ((slabTriad O i j).carrier ∪ (slabTriad O i k).carrier) ↔
      y ∈ (slabTriad O i j).carrier := by
  have hs : x ∉ S := fun h => disjoint_left.1 (freeBand_off_slab O i j) (hfree h) hx
  have hk : x ∉ (slabTriad O i k).carrier :=
    fun h => disjoint_left.1 (slab_carriers_pairwise O i hjk) hx h
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hs,
    (slabTriad O i k).compact.isClosed.isOpen_compl.mem_nhds hk] with y hyS hyK
  exact (or_iff_right hyS).trans (or_iff_left hyK)

def MarkSlabWallPoint (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) (x : W U) : Prop :=
  ∃ p ∈ frontier (baseFor O i j), ∃ a ∈ Icc collarZero (shortDepth O i),
    x = (boundaryCollar U).map (p,a)

private theorem mark_slab_chart_or_wall (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    {T : Set (W U)} (x : T) (hx : x.val ∈ (slabTriad O i j).carrier)
    (hg : ∀ᶠ y in 𝓝 x.val, y ∈ T ↔ y ∈ (slabTriad O i j).carrier) :
    HasMarkChart x ∨ MarkSlabWallPoint O i j x.val := by
  obtain ⟨⟨p,a⟩,⟨hp,ha⟩,he⟩ := hx
  by_cases hp' : p ∈ interior (baseFor O i j)
  · exact Or.inl (mark_slab_chart_over_base_interior O i j x hp' ha.2 he.symm hg)
  · exact Or.inr ⟨p,⟨subset_closure hp,hp'⟩,a,ha,he.symm⟩

theorem joint_y_chart_or_slab_wall (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (x : ((jointLayout O B X).Yplus i).carrier) :
    HasMarkChart x ∨ MarkSlabWallPoint O i .yAway x.val ∨ MarkSlabWallPoint O i .yToward x.val := by
  let S := (rawMotionAt O i).finish '' rawY O i
  have hS : IsCompact S := (rawY_compact O i).image (finish_continuous (rawMotionAt O i))
  have hSf : S ⊆ freeBand O i := by
    rintro y ⟨z,hz,rfl⟩
    exact (rawMotionAt O i).free 1 (smoothImage_free O i
      (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le) hz)
  have hx := x.property
  change x.val ∈ S ∨ x.val ∈ (slabTriad O i .yAway).carrier ∨ x.val ∈ (slabTriad O i .yToward).carrier at hx
  rcases hx with h | h | h
  · exact Or.inl (joint_y_chamber_chart O B X i x h)
  · obtain h₁ | h₂ := mark_slab_chart_or_wall O i .yAway x h
      (mark_slab_germ O i (k := .yToward) (by decide) hS hSf h)
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₂)
  · have hg : ∀ᶠ y in 𝓝 x.val, y ∈ ((jointLayout O B X).Yplus i).carrier ↔
        y ∈ (slabTriad O i .yToward).carrier := by
      filter_upwards [mark_slab_germ O i (k := .yAway) (by decide) hS hSf h] with y hy
      exact (or_congr Iff.rfl or_comm).trans hy
    obtain h₁ | h₂ := mark_slab_chart_or_wall O i .yToward x h hg
    · exact Or.inl h₁
    · exact Or.inr (Or.inr h₂)

theorem joint_q_chart_or_slab_wall (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (x : ((jointLayout O B X).Qplus i).carrier) :
    HasMarkChart x ∨ MarkSlabWallPoint O i .qAway x.val ∨ MarkSlabWallPoint O i .qToward x.val := by
  let S := (rawMotionAt O i).finish '' rawQ O i
  have hS : IsCompact S := (rawQ_compact O i).image (finish_continuous (rawMotionAt O i))
  have hSf : S ⊆ freeBand O i := by
    rintro y ⟨z,hz,rfl⟩
    exact (rawMotionAt O i).free 1 (smoothImage_free O i
      (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le) hz)
  have hx := x.property
  change x.val ∈ S ∨ x.val ∈ (slabTriad O i .qAway).carrier ∨ x.val ∈ (slabTriad O i .qToward).carrier at hx
  rcases hx with h | h | h
  · exact Or.inl (joint_q_chamber_chart O B X i x h)
  · obtain h₁ | h₂ := mark_slab_chart_or_wall O i .qAway x h
      (mark_slab_germ O i (k := .qToward) (by decide) hS hSf h)
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₂)
  · have hg : ∀ᶠ y in 𝓝 x.val, y ∈ ((jointLayout O B X).Qplus i).carrier ↔
        y ∈ (slabTriad O i .qToward).carrier := by
      filter_upwards [mark_slab_germ O i (k := .qAway) (by decide) hS hSf h] with y hy
      exact (or_congr Iff.rfl or_comm).trans hy
    obtain h₁ | h₂ := mark_slab_chart_or_wall O i .qToward x h hg
    · exact Or.inl h₁
    · exact Or.inr (Or.inr h₂)

end Poincare4D.H2K
