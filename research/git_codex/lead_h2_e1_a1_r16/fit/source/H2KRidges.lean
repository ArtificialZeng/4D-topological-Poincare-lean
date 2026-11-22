import H2KEndRead
import H2KStatements
import H2JTopRidge
import H2JBottomRidge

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

def bottomRidge (O : AnchoredOutput seed) (i n : ℕ) : Set (W U) :=
  bottomSlice U (squeezeScale_pos O i) ((squeezeScale_le O i).trans (by norm_num)) ''
    (bottom (U : Set P)) ⁻¹' frontier (O.ends.raw.tail n)

theorem bottomRidge_compact (O : AnchoredOutput seed) (i n : ℕ) :
    IsCompact (bottomRidge O i n) := by
  have hfront : IsCompact (frontier (O.ends.raw.tail n)) := by
    apply (tail_shell_compact O 0 n).of_isClosed_subset isClosed_frontier
    intro x hx
    exact ⟨by rw [O.ends.raw.zero]; trivial,hx.2⟩
  exact (seed.bottom_proper.isCompact_preimage hfront).image
    (bottomSlice_smooth (U := U) (squeezeScale_pos O i) ((squeezeScale_le O i).trans (by norm_num))).continuous

theorem bottomRidge_nonempty (O : AnchoredOutput seed) (i : ℕ) {n : ℕ} (hn : 0 < n) :
    (bottomRidge O i n).Nonempty := by
  obtain ⟨x,hx,hb⟩ := positive_frontier_meets_side O .bottom hn
  obtain ⟨p,rfl⟩ := (show x ∈ range (bottom (U : Set P)) from hb)
  exact ⟨_,p,hx,rfl⟩

def topRidge (O : AnchoredOutput seed) (i n : ℕ) : Set (W U) :=
  topSlice U (squeezeScale_pos O i) ((squeezeScale_le O i).trans (by norm_num)) ''
    top (U : Set P) ⁻¹' frontier (O.ends.raw.tail n)

theorem topRidge_compact (O : AnchoredOutput seed) (i n : ℕ) :
    IsCompact (topRidge O i n) := by
  have hfront : IsCompact (frontier (O.ends.raw.tail n)) := by
    apply (tail_shell_compact O 0 n).of_isClosed_subset isClosed_frontier
    intro _ hx
    exact ⟨by rw [O.ends.raw.zero]; trivial,hx.2⟩
  exact (seed.top_proper.isCompact_preimage hfront).image
    (topSlice_smooth (U := U) (squeezeScale_pos O i) ((squeezeScale_le O i).trans (by norm_num))).continuous

theorem topRidge_nonempty (O : AnchoredOutput seed) (i : ℕ) {n : ℕ} (hn : 0 < n) :
    (topRidge O i n).Nonempty := by
  obtain ⟨x,hx,hb⟩ := positive_frontier_meets_side O .top hn
  obtain ⟨p,rfl⟩ := (show x ∈ range (top (U : Set P)) from hb)
  exact ⟨_,p,hx,rfl⟩

def ridgeAt (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) : Set (W U) :=
  if j.1 then topRidge O i (cutIndex O i j.2) else bottomRidge O i (cutIndex O i j.2)

def ridgeRegion (O : AnchoredOutput seed) (i : ℕ) (s : Bool) : Set (W U) :=
  if s then backedByCap U ∩ level U ⁻¹' Ioo (1-3*squeezeScale O i/4) (1-3*squeezeScale O i/8)
  else level U ⁻¹' Ioo (3*squeezeScale O i/8) (3*squeezeScale O i/4)

theorem ridgeRegion_open (O : AnchoredOutput seed) (i : ℕ) (s : Bool) :
    IsOpen (ridgeRegion O i s) := by
  cases s
  · exact isOpen_Ioo.preimage (continuous_level U)
  · exact (backedByCap_open U).inter (isOpen_Ioo.preimage (continuous_level U))

theorem ridgeAt_inside (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) :
    ridgeAt O i j ⊆ ridgeRegion O i j.1 := by
  rcases j with ⟨s,k⟩
  have hb := squeezeScale_pos O i
  cases s
  · rintro _ ⟨p,_,rfl⟩
    change level U (bottomSlice U hb _ p) ∈ Ioo (3*squeezeScale O i/8) (3*squeezeScale O i/4)
    rw [bottomSlice_level]
    exact ⟨by linarith,by linarith⟩
  · rintro _ ⟨p,_,rfl⟩
    refine ⟨p.property,?_⟩
    change level U (topSlice U hb _ p) ∈ Ioo (1-3*squeezeScale O i/4) (1-3*squeezeScale O i/8)
    rw [topSlice_level]
    exact ⟨by linarith,by linarith⟩

theorem ridgeRegion_clear (O : AnchoredOutput seed) (i : ℕ) (s : Bool) :
    ridgeRegion O i s ⊆ freeBand O i ∩ range (boundaryCollar U).map := by
  have hb := squeezeScale_le O i
  rw [range_boundaryCollar,range_bottomStrip,range_topStrip]
  cases s
  · intro x hx
    change level U x ∈ Ioo (3*squeezeScale O i/8) (3*squeezeScale O i/4) at hx
    refine ⟨⟨hx.1,?_⟩,Or.inl ?_⟩
    · change level U x < 1-3*squeezeScale O i/8
      linarith [hx.2]
    · change level U x ≤ 1/4
      linarith [hx.2]
  · intro x hx
    have hcap : x ∈ backedByCap U := hx.1
    have hl : 1-3*squeezeScale O i/4 < level U x := hx.2.1
    have hu : level U x < 1-3*squeezeScale O i/8 := hx.2.2
    refine ⟨⟨?_,hu⟩,Or.inr ⟨hcap,?_⟩⟩
    · change 3*squeezeScale O i/8 < level U x
      linarith
    · change 3/4 ≤ level U x
      linarith

theorem ridgeAt_compact (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) :
    IsCompact (ridgeAt O i j) := by
  rcases j with ⟨s,k⟩
  cases s
  · exact bottomRidge_compact O i _
  · exact topRidge_compact O i _

theorem ridgeAt_nonempty (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole)
    (hn : 0 < cutIndex O i j.2) :
    (ridgeAt O i j).Nonempty := by
  rcases j with ⟨s,k⟩
  cases s
  · exact bottomRidge_nonempty O i hn
  · exact topRidge_nonempty O i hn

end Poincare4D.H2K
