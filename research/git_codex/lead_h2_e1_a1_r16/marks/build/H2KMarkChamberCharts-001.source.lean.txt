import H2KMarkRawAtlas
import H2KMarkOffSupport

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

private theorem mark_chamber_eventual (O : AnchoredOutput seed) (i : ℕ) {S A : Set (W U)}
    (hA : Disjoint (freeBand O i) A) {x : W U} (hfree : x ∈ freeBand O i)
    (hbox : ∀ j : Bool × CutRole, ∀ hn : 0 < cutIndex O i j.2,
      x ∉ (chosenBox O i j hn).localBox.region) :
    ∀ᶠ y in 𝓝 x, y ∈ ((rawMotionAt O i).finish '' S ∪ A) ↔ y ∈ S := by
  have hnos : x ∉ markSupport O i := fun h => by
    obtain ⟨j,hn,hx⟩ := markSupport_boxes O i h
    exact hbox j hn hx
  filter_upwards [(freeBand_open O i).mem_nhds hfree,markMotion_image_germ O i S hnos] with y hy hread
  exact (or_iff_left (fun h => disjoint_left.1 hA hy h)).trans hread

theorem joint_y_chamber_chart (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (x : ((jointLayout O B X).Yplus i).carrier)
    (hx : x.val ∈ (rawMotionAt O i).finish '' rawY O i) :
    HasMarkChart x := by
  by_cases hh : ∃ j : Bool × CutRole, ∃ hn : 0 < cutIndex O i j.2,
      x.val ∈ (chosenBox O i j hn).localBox.region
  · obtain ⟨j,hn,hm⟩ := hh
    exact (joint_ridge_charts O B X i j hn).1 x hm
  have hbox j hn (h : x.val ∈ (chosenBox O i j hn).localBox.region) : False := hh ⟨j,hn,h⟩
  have hn := ((canonical_selection O).1.2.2.1 i)
  have hS := forward_Y_in_whole i hn.2.1.le
  have hfree : x.val ∈ freeBand O i := by
    obtain ⟨y,hy,he⟩ := hx
    rw [← he]
    exact (rawMotionAt O i).free 1 (smoothImage_free O i hS hy)
  apply mark_raw_chamber_chart_off_boxes O i .first .middle hn.1 hS x _ hbox
  exact mark_chamber_eventual O i (S := rawY O i)
    ((freeBand_off_slabs O i).mono_right subset_union_left) hfree hbox

theorem joint_q_chamber_chart (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (x : ((jointLayout O B X).Qplus i).carrier)
    (hx : x.val ∈ (rawMotionAt O i).finish '' rawQ O i) :
    HasMarkChart x := by
  by_cases hh : ∃ j : Bool × CutRole, ∃ hn : 0 < cutIndex O i j.2,
      x.val ∈ (chosenBox O i j hn).localBox.region
  · obtain ⟨j,hn,hm⟩ := hh
    exact (joint_ridge_charts O B X i j hn).2 x hm
  have hbox j hn (h : x.val ∈ (chosenBox O i j hn).localBox.region) : False := hh ⟨j,hn,h⟩
  have hn := ((canonical_selection O).1.2.2.1 i)
  have hS := forward_Q_in_whole i hn.1.le
  have hfree : x.val ∈ freeBand O i := by
    obtain ⟨y,hy,he⟩ := hx
    rw [← he]
    exact (rawMotionAt O i).free 1 (smoothImage_free O i hS hy)
  apply mark_raw_chamber_chart_off_boxes O i .middle .finish hn.2.1 hS x _ hbox
  exact mark_chamber_eventual O i (S := rawQ O i)
    ((freeBand_off_slabs O i).mono_right subset_union_right) hfree hbox

theorem joint_chambers_nonempty (O : AnchoredOutput seed) (i : ℕ) :
    ((rawMotionAt O i).finish '' rawY O i ∩ (rawMotionAt O i).finish '' rawQ O i).Nonempty := by
  let j : Bool × CutRole := (false,.middle)
  have hn : 0 < cutIndex O i j.2 := Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 i).1
  let J := chosenBox O i j hn
  obtain ⟨x,hx⟩ := ridgeAt_nonempty O i j hn
  have hC := J.source_within (J.localBox.K_in hx)
  have hf := (J.depths.zero_iff x hC).2 hx
  have hr := rawYQZ_read J.depths (chosenClearance_spec O i j).2.2 hC
  have hY : x ∈ rawY O i := hr.1.2 (by rw [hf]; exact ⟨le_rfl,le_rfl⟩)
  have hQ : x ∈ rawQ O i := hr.2.1.2 (by rw [hf]; exact ⟨le_rfl,le_rfl⟩)
  exact ⟨_,mem_image_of_mem _ hY,mem_image_of_mem _ hQ⟩

end Poincare4D.H2K
