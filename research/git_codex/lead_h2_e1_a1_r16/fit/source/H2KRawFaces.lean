import H2KCutModels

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

theorem smoothImage_compact (O : AnchoredOutput seed) (i : ℕ)
    {C : Set (W U)} (hC : IsCompact C) (h : C ⊆ whole O i) :
    IsCompact (smoothImage O i h) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  apply isCompact_range
  exact (smoothTrack O i).continuous.comp (continuous_const.prodMk (inc _ _ h).continuous)

theorem rawY_compact (O : AnchoredOutput seed) (i : ℕ) : IsCompact (rawY O i) :=
  smoothImage_compact O i (tail_shell_compact O _ _) _

theorem rawQ_compact (O : AnchoredOutput seed) (i : ℕ) : IsCompact (rawQ O i) :=
  smoothImage_compact O i (tail_shell_compact O _ _) _

theorem rawZ_compact (O : AnchoredOutput seed) (i : ℕ) : IsCompact (rawZ O i) :=
  smoothImage_compact O i (tail_shell_compact O _ _) _

def capAt (O : AnchoredOutput seed) (i : ℕ) (s : Bool) (S : Set (W U)) : Set (W U) :=
  S ∩ ridgeDepth O i s ⁻¹' {0}

theorem capAt_compact (O : AnchoredOutput seed) (i : ℕ) (s : Bool)
    {S : Set (W U)} (hS : IsCompact S) : IsCompact (capAt O i s S) :=
  hS.inter_right (isClosed_singleton.preimage (ridgeDepth_smooth O i s).continuous)

theorem capAt_opposite (O : AnchoredOutput seed) (i : ℕ) (s : Bool) (S T : Set (W U)) :
    Disjoint (capAt O i s S) (capAt O i (!s) T) := by
  refine disjoint_left.2 ?_
  intro x hx hy
  have hb := squeezeScale_le O i
  cases s
  · have h : level U x-squeezeScale O i/2 = 0 := hx.2
    have h' : 1-squeezeScale O i/2-level U x = 0 := hy.2
    linarith
  · have h : 1-squeezeScale O i/2-level U x = 0 := hx.2
    have h' : level U x-squeezeScale O i/2 = 0 := hy.2
    linarith

def originalCut (O : AnchoredOutput seed) (i : ℕ) (k : CutRole) : Set (W U) :=
  frontier (tail (canonicalWindows O) (cutIndex O i k))

theorem originalCut_compact (O : AnchoredOutput seed) (i : ℕ) (k : CutRole) :
    IsCompact (originalCut O i k) := by
  apply (tail_shell_compact O 0 (cutIndex O i k)).of_isClosed_subset isClosed_frontier
  intro x hx
  exact ⟨by rw [O.ends.raw.zero]; trivial,hx.2⟩

theorem first_in_Y (O : AnchoredOutput seed) (i : ℕ) :
    originalCut O i .first ⊆ (canonicalWindows O).Y i := by
  intro x hx
  exact ⟨(O.ends.raw.closed _).frontier_subset hx,fun hm =>
    hx.2 (e1a_nested_interior O ((canonical_selection O).1.2.2.1 i).1 (interior_subset hm))⟩

theorem middle_in_Y (O : AnchoredOutput seed) (i : ℕ) :
    originalCut O i .middle ⊆ (canonicalWindows O).Y i := by
  intro x hx
  exact ⟨interior_subset (e1a_nested_interior O ((canonical_selection O).1.2.2.1 i).1
    ((O.ends.raw.closed _).frontier_subset hx)),hx.2⟩

theorem middle_in_Q (O : AnchoredOutput seed) (i : ℕ) :
    originalCut O i .middle ⊆ (canonicalWindows O).Q i := by
  intro x hx
  exact ⟨(O.ends.raw.closed _).frontier_subset hx,fun hm =>
    hx.2 (e1a_nested_interior O ((canonical_selection O).1.2.2.1 i).2.1 (interior_subset hm))⟩

theorem finish_in_Q (O : AnchoredOutput seed) (i : ℕ) :
    originalCut O i .finish ⊆ (canonicalWindows O).Q i := by
  intro x hx
  exact ⟨interior_subset (e1a_nested_interior O ((canonical_selection O).1.2.2.1 i).2.1
    ((O.ends.raw.closed _).frontier_subset hx)),hx.2⟩

theorem originalCut_in_whole (O : AnchoredOutput seed) (i : ℕ) (k : CutRole) :
    originalCut O i k ⊆ whole O i := by
  let h := (canonical_selection O).1.2.2.1 i
  cases k
  · exact (first_in_Y O i).trans (forward_Y_in_whole i h.2.1.le)
  · exact (middle_in_Y O i).trans (forward_Y_in_whole i h.2.1.le)
  · exact (finish_in_Q O i).trans (forward_Q_in_whole i h.1.le)

def rawCut (O : AnchoredOutput seed) (i : ℕ) (k : CutRole) : Set (W U) :=
  smoothImage O i (originalCut_in_whole O i k)

theorem rawCut_compact (O : AnchoredOutput seed) (i : ℕ) (k : CutRole) :
    IsCompact (rawCut O i k) := smoothImage_compact O i (originalCut_compact O i k) _

theorem rawFirst_in_Y (O : AnchoredOutput seed) (i : ℕ) :
    rawCut O i .first ⊆ rawY O i := smoothImage_mono O i (first_in_Y O i)

theorem rawMiddle_in_Y (O : AnchoredOutput seed) (i : ℕ) :
    rawCut O i .middle ⊆ rawY O i := smoothImage_mono O i (middle_in_Y O i)

theorem rawMiddle_in_Q (O : AnchoredOutput seed) (i : ℕ) :
    rawCut O i .middle ⊆ rawQ O i := smoothImage_mono O i (middle_in_Q O i)

theorem rawFinish_in_Q (O : AnchoredOutput seed) (i : ℕ) :
    rawCut O i .finish ⊆ rawQ O i := smoothImage_mono O i (finish_in_Q O i)

private theorem depth_zero_iff (O : AnchoredOutput seed) (n : ℕ) (x : W U) :
    (a3TailDepth O n).value x = 0 ↔ x ∈ frontier (O.ends.raw.tail n) := by
  let D := a3TailDepth O n
  constructor
  · intro h
    exact ⟨subset_closure ((D.tail_iff x).2 h.ge),fun hx => by
      have hpos := (D.interior_iff x).1 hx
      linarith⟩
  · intro h
    exact le_antisymm (le_of_not_gt (fun hx => h.2 ((D.interior_iff x).2 hx)))
      ((D.tail_iff x).1 ((O.ends.raw.closed n).frontier_subset h))


theorem rawCut_read {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole} {C : Set (W U)}
    (D : RidgeDepthData O i j C) (hc : C ⊆ germRegion O i j) {x : W U} (hx : x ∈ C)
    (hg : ridgeDepth O i j.1 x = 0) :
    x ∈ rawCut O i j.2 ↔ D.cut x = 0 := by
  have hread := smoothImage_germ_read O i (originalCut_in_whole O i j.2) (hc hx)
  have he : x ∈ endReadBand (squeezeScale O i) j.1 := by
    rcases j with ⟨s,k⟩
    cases s
    · exact ⟨sub_nonneg.1 hg.ge,(hc hx).1.2.le⟩
    · exact ⟨(hc hx).1.1,(hc hx).1.2.1.le,sub_nonneg.1 hg.ge⟩
  rw [rawCut,hread,hg]
  have hh := D.read ⟨hx,he⟩
  change D.cut x = (a3TailDepth O (cutIndex O i j.2)).value
    (endRead (squeezeScale O i) j.1 x) at hh
  rw [hh]
  simpa only [le_refl,true_and,originalCut,tail] using
    (depth_zero_iff O (cutIndex O i j.2) (endRead (squeezeScale O i) j.1 x)).symm

theorem otherCut_off_germ (O : AnchoredOutput seed) (i : ℕ)
    {j : Bool × CutRole} {k : CutRole} (hn : k ≠ j.2) {x : W U}
    (hx : x ∈ germRegion O i j) : x ∉ rawCut O i k := by
  intro h
  have hz := ((smoothImage_germ_read O i (originalCut_in_whole O i k) hx).1 h).2
  let p := endRead (squeezeScale O i) j.1 x
  have hp : p ∈ cutZone O i j.2 := hx.2
  have hz' : p ∈ originalCut O i k := hz
  have hcl := (O.ends.raw.closed _).frontier_subset hz'
  have hfm := ((canonical_selection O).1.2.2.1 i).1
  have hmf := ((canonical_selection O).1.2.2.1 i).2.1
  rcases j with ⟨s,j⟩
  cases j <;> cases k
  all_goals try exact hn rfl
  · exact hp hcl
  · exact hp (interior_subset (e1a_nested_interior O hmf hcl))
  · exact hz'.2 hp.1
  · exact hp.2 hcl
  · exact hz'.2 (e1a_nested_interior O hfm (interior_subset hp))
  · exact hz'.2 hp

end Poincare4D.H2K
