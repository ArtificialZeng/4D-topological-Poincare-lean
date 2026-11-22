import H2JBottomRidge
import H2JBottomTrack

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2R5 A2X A2XFit NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def fittedSlabs (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  (canonicalFit O i).Yslabs.carrier ∪ (canonicalFit O i).Qslabs.carrier

theorem fittedSlabs_compact (O : AnchoredOutput seed) (i : ℕ) : IsCompact (fittedSlabs O i) :=
  (((canonicalFit O i).Yslabs.away.compact).union (canonicalFit O i).Yslabs.toward.compact).union
    (((canonicalFit O i).Qslabs.away.compact).union (canonicalFit O i).Qslabs.toward.compact)

def firstBottomNeighbourhood (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  ((level U) ⁻¹' Ioo 0 (3*(canonicalFit O i).b/4) ∩
    (bottomPreimage (U := U) (canonicalFit O i).b) ⁻¹' (O.ends.raw.tail ((canonicalWindows O).middle i))ᶜ) \
      fittedSlabs O i

theorem firstBottomNeighbourhood_open (O : AnchoredOutput seed) (i : ℕ) :
    IsOpen (firstBottomNeighbourhood O i) :=
  ((isOpen_Ioo.preimage (continuous_level U)).inter
    ((O.ends.raw.closed _).isOpen_compl.preimage (bottomPreimage_continuous _))).sdiff
      (fittedSlabs_compact O i).isClosed

/-- The first positive ridge on the designated upper physical side is
already cleared by the accepted fit. The upper footprints lie in Q, and
the remaining slab is on the opposite physical end. -/
theorem firstBottom_clearance (O : AnchoredOutput seed) (i : ℕ)
    (hs : upperSide (canonicalWindows O) i = .bottom) :
    pushedBottomRidge O i ((canonicalWindows O).first i) ⊆ firstBottomNeighbourhood O i := by
  let w := canonicalWindows O
  let D := canonicalFit O i
  have hfm := ((canonical_selection O).1.2.2.1 i).1
  rintro x ⟨p,hp,rfl⟩
  let x := bottomSlice U D.b_pos D.b_le p
  have hfoot : foot U (Sum.inl p) = bottom (U : Set P) p := (boundaryCollar U).base_bottom p
  have hm : bottom (U : Set P) p ∉ tail w (w.middle i) :=
    fun h => hp.2 (e1a_nested_interior O hfm h)
  have hmP : Sum.inl p ∉ D.yToward ∪ D.qAway ∪ D.qToward := by
    intro h
    have hq := (D.upper_contained _ h collarZero D.upperClearance_pos).1
    change foot U (Sum.inl p) ∈ tail w (w.middle i) at hq
    rw [hfoot] at hq
    exact hm hq
  have hL : lowerSide (canonicalWindows O) i = .top := by
    rcases sides_opposite (canonicalWindows O) i with h | h
    · exact False.elim (by rw [hs] at h; exact (by decide : H1.Handle.Side.bottom ≠ .top) h.2)
    · exact h.1
  have hl : Sum.inl p ∉ D.yAway := by
    intro hp
    have h := D.yAway_side hp
    rw [hL] at h
    simp [endBases] at h
  have exclude {B : Set (P ⊕ U)} {hB : IsCompact B} (hh : Sum.inl p ∉ B) :
      x ∉ (D.triad B hB).carrier := by
    rintro ⟨q,hq,he⟩
    have he' : (boundaryCollar U).map q = (boundaryCollar U).map (Sum.inl p,D.depth) := he
    have h := congrArg Prod.fst ((boundaryCollar U).embedding.injective he')
    change q.1 = Sum.inl p at h
    exact hh (h ▸ hq.1)
  have hr₀ := exclude (hB := D.yAway_compact) hl
  have hr₁ := exclude (hB := D.yToward_compact) (fun h => hmP (Or.inl (Or.inl h)))
  have hr₂ := exclude (hB := D.qAway_compact) (fun h => hmP (Or.inl (Or.inr h)))
  have hr₃ := exclude (hB := D.qToward_compact) (fun h => hmP (Or.inr h))
  refine ⟨⟨?_,?_⟩,fun h => h.elim (fun h => h.elim hr₀ hr₁) (fun h => h.elim hr₂ hr₃)⟩
  · change level U x ∈ Ioo 0 (3*D.b/4)
    rw [bottomSlice_level]
    exact ⟨by linarith [D.b_pos],by linarith [D.b_pos]⟩
  · change bottomPreimage D.b x ∉ tail w (w.middle i)
    rw [bottomSlice_read]
    exact hm

theorem firstBottom_positive (O : AnchoredOutput seed) (i : ℕ)
    (hs : upperSide (canonicalWindows O) i = .bottom) :
    0 < (canonicalWindows O).first i := by
  by_contra! h
  have h₀ : (canonicalWindows O).first i = 0 := by omega
  rw [upperSide,h₀] at hs
  simp at hs

/-- The exact common bottom read of the actual Y and whole carrier. -/
theorem firstBottom_carrier_read (O : AnchoredOutput seed) (i : ℕ) {f : W U → ℝ}
    (hf : EqOn f ((a3TailDepth O ((canonicalWindows O).first i)).value ∘ bottomPreimage (canonicalFit O i).b)
      (bottomReadBand (canonicalFit O i).b)) {x : W U} (hx : x ∈ firstBottomNeighbourhood O i) :
    let g := pushedInwardDepth O i .bottom
    (x ∈ (canonicalY O i).carrier ↔ 0 ≤ f x ∧ 0 ≤ g x) ∧
    (x ∈ (canonicalZ O i).carrier ↔ 0 ≤ f x ∧ 0 ≤ g x) := by
  let w := canonicalWindows O
  let D := canonicalFit O i
  let g := pushedInwardDepth O i .bottom
  have hmf := ((canonical_selection O).1.2.2.1 i).2.1.le
  have hxSl : x ∉ fittedSlabs O i := hx.2
  have hxR : bottomPreimage D.b x ∉ tail w (w.middle i) := hx.1.2
  have hxHi : level U x < 3*D.b/4 := hx.1.1.2
  have hdatum {S : Set (W U)} (hS : S ⊆ w.whole i)
      (hEq : bottomPreimage D.b x ∈ S ↔ bottomPreimage D.b x ∈ tail w (w.first i)) :
      (x ∈ range (fun y : S => D.track (1,⟨y.val,hS y.property⟩))) ↔ 0 ≤ f x ∧ 0 ≤ g x := by
    by_cases hg : 0 ≤ g x
    · have hBand : x ∈ bottomReadBand (U := U) D.b := ⟨by dsimp [g,pushedInwardDepth] at hg; linarith,hxHi.le⟩
      rw [bottom_image_read D hS hBand,hEq,(a3TailDepth O (w.first i)).tail_iff]
      exact (iff_of_eq (congrArg (fun z : ℝ => 0 ≤ z) (hf hBand).symm)).trans (and_iff_left hg).symm
    · have hnx : x ∉ range (fun y : S => D.track (1,⟨y.val,hS y.property⟩)) := by
        rintro ⟨y,hy⟩
        have ht := D.track_one_band ⟨⟨y.val,hS y.property⟩,hy⟩
        exact hg (sub_nonneg.2 ht.1)
      exact iff_of_false hnx (fun h => hg h.2)
  constructor
  · change x ∈ (D.Yplus hmf).carrier ↔ _
    rw [D.Yplus_carrier hmf,mem_union,or_iff_left (fun h => hxSl (Or.inl h))]
    exact hdatum (forward_Y_in_whole i hmf)
      ⟨fun h => h.1,fun h => ⟨h,fun h' => hxR (interior_subset h')⟩⟩
  · change x ∈ D.Z.carrier ↔ _
    have hh : x ∉ D.Yslabs.carrier ∪ D.Qslabs.carrier := hxSl
    rw [D.Z_carrier,mem_union,or_iff_left hh]
    exact hdatum (Subset.rfl)
      ⟨fun h => h.1,fun h => ⟨h,fun h' => hxR ((tail_antitone (O := O) hmf) (interior_subset h'))⟩⟩

end Poincare4D.H2J
