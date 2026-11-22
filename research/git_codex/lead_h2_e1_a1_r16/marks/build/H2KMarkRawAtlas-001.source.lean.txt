import H2KMarkRawMiddle
import H2KMarkRawCaps
import H2KMarkRidgeAtlas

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

theorem mark_raw_chamber_chart_off_boxes (O : AnchoredOutput seed) (i : ℕ) (j k : CutRole)
    (hjk : cutIndex O i j < cutIndex O i k)
    (hS : O.ends.raw.tail (cutIndex O i j) \ interior (O.ends.raw.tail (cutIndex O i k)) ⊆ whole O i)
    {T : Set (W U)} (x : T)
    (hT : ∀ᶠ y in 𝓝 x.val, y ∈ T ↔ y ∈ smoothImage O i hS)
    (hbox : ∀ l : Bool × CutRole, ∀ hn : 0 < cutIndex O i l.2,
      x.val ∉ (chosenBox O i l hn).localBox.region) :
    HasMarkChart x := by
  let S := O.ends.raw.tail (cutIndex O i j) \ interior (O.ends.raw.tail (cutIndex O i k))
  have hX := hT.self_of_nhds.1 x.property
  obtain ⟨z,hz⟩ := hX
  have hb := squeezeScale_pos O i
  have hl := squeezeScale_le O i
  have h₄ : squeezeScale O i ≤ 1/4 := hl.trans (by norm_num)
  have hlevel : level U x.val = smoothSqueeze (squeezeScale O i) (level U z.val) := by
    rw [← hz,smoothTrack_finish_level]
  have hbase : x.val.val.1 = z.val.val.1 := by rw [← hz]; rfl
  have hf := mark_free_off_physical O i (smoothImage_free O i hS ⟨z,hz⟩)
  by_cases h0 : level U z.val = 0
  · let p := z.val.val.1
    have hZ : z.val = bottom (U : Set P) p := Subtype.ext (Prod.ext rfl (Subtype.ext h0))
    have hx : x.val = bottomSlice U hb h₄ p := by
      apply Subtype.ext
      apply Prod.ext
      · exact hbase
      apply Subtype.ext
      change level U x.val = level U (bottomSlice U hb h₄ p)
      rw [hlevel,h0,(smoothSqueeze_endpoints hb hl).1,bottomSlice_level]
    have hn (l : CutRole) : z.val ∉ frontier (O.ends.raw.tail (cutIndex O i l)) := by
      intro hm
      have hr : x.val ∈ ridgeAt O i (false,l) := by
        refine ⟨p,?_,hx.symm⟩
        change _ ∈ frontier (O.ends.raw.tail (cutIndex O i l))
        rwa [← hZ]
      exact hbox (false,l) (e1a_lower_frontier_pos O hm)
        ((chosenBox O i (false,l) (e1a_lower_frontier_pos O hm)).localBox.K_in hr)
    have hp : bottom (U : Set P) p ∈ interior S :=
      hZ ▸ e1a_shell_interior_of_off_frontiers O z.property (hn j) (hn k)
    refine ⟨∅,mark_indoor_scalar_chart x hf (ridgeDepth O i false)
      (.of_forall (ridgeDepth_smooth O i false)) (mark_end_depth_rank O i false _) ?_⟩
    have hg := mark_raw_bottom_germ O i hS p hp
    dsimp only at hg
    rw [← hx] at hg
    filter_upwards [hT,hg] with _ h₁ h₂
    exact h₁.trans h₂
  by_cases h1 : level U z.val = 1
  · have hzU : z.val.val.1 ∈ U :=
      z.val.property.resolve_left (fun h => (not_lt_of_ge h1.ge) h)
    let p : U := ⟨z.val.val.1,hzU⟩
    have hZ : z.val = top (U : Set P) p := Subtype.ext (Prod.ext rfl (Subtype.ext h1))
    have hx : x.val = topSlice U hb h₄ p := by
      apply Subtype.ext
      apply Prod.ext
      · exact hbase
      apply Subtype.ext
      change level U x.val = level U (topSlice U hb h₄ p)
      rw [hlevel,h1,(smoothSqueeze_endpoints hb hl).2,topSlice_level]
    have hn (l : CutRole) : z.val ∉ frontier (O.ends.raw.tail (cutIndex O i l)) := by
      intro hm
      have hr : x.val ∈ ridgeAt O i (true,l) := by
        refine ⟨p,?_,hx.symm⟩
        change _ ∈ frontier (O.ends.raw.tail (cutIndex O i l))
        rwa [← hZ]
      exact hbox (true,l) (e1a_lower_frontier_pos O hm)
        ((chosenBox O i (true,l) (e1a_lower_frontier_pos O hm)).localBox.K_in hr)
    have hp : top (U : Set P) p ∈ interior S :=
      hZ ▸ e1a_shell_interior_of_off_frontiers O z.property (hn j) (hn k)
    refine ⟨∅,mark_indoor_scalar_chart x hf (ridgeDepth O i true)
      (.of_forall (ridgeDepth_smooth O i true)) (mark_end_depth_rank O i true _) ?_⟩
    have hg := mark_raw_top_germ O i hS p hp
    dsimp only at hg
    rw [← hx] at hg
    filter_upwards [hT,hg] with _ h₁ h₂
    exact h₁.trans h₂
  have hlz : level U z.val ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne z.val.val.2.property.1 (Ne.symm h0),lt_of_le_of_ne z.val.val.2.property.2 h1⟩
  have hm : x.val ∈ markBetweenCaps O i := by
    change level U x.val ∈ Ioo (squeezeScale O i/2) (1-squeezeScale O i/2)
    constructor
    · rw [hlevel,← (smoothSqueeze_endpoints hb hl).1]
      exact smoothSqueeze_strict hb hlz.1
    · rw [hlevel,← (smoothSqueeze_endpoints hb hl).2]
      exact smoothSqueeze_strict hb hlz.2
  exact ⟨∅,mark_raw_middle_chart O i hjk hS x hm hf hT⟩

end Poincare4D.H2K
