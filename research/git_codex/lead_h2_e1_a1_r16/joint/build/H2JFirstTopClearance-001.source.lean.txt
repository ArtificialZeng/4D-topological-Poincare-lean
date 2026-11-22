import H2JFirstClearance
import H2JTopRidge
import H2JTopTrack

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

def firstTopNeighbourhood (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  ((backedByCap U ∩ level U ⁻¹' Ioo (1-3*(canonicalFit O i).b/4) 1) ∩
    (topPreimage (U := U) (canonicalFit O i).b) ⁻¹' (O.ends.raw.tail ((canonicalWindows O).middle i))ᶜ) \
      fittedSlabs O i

theorem firstTopNeighbourhood_open (O : AnchoredOutput seed) (i : ℕ) :
    IsOpen (firstTopNeighbourhood O i) := by
  let T := backedByCap U ∩ topPreimage (U := U) (canonicalFit O i).b ⁻¹'
    (O.ends.raw.tail ((canonicalWindows O).middle i))ᶜ
  have hT : IsOpen T := (topPreimage_continuousOn _).isOpen_inter_preimage
    (backedByCap_open U) (O.ends.raw.closed _).isOpen_compl
  have hI : IsOpen (level U ⁻¹' Ioo (1-3*(canonicalFit O i).b/4) 1) :=
    isOpen_Ioo.preimage (continuous_level U)
  have h := (hT.inter hI).sdiff (fittedSlabs_compact O i).isClosed
  convert h using 1
  ext x
  change (((x ∈ backedByCap U ∧ level U x ∈ Ioo _ _) ∧ _) ∧ _) ↔ (((x ∈ backedByCap U ∧ _) ∧ _) ∧ _)
  tauto

/-- The first positive ridge on the designated upper physical side is
already cleared by the accepted fit. The upper footprints lie in Q, and
the remaining slab is on the opposite physical end. -/
theorem firstTop_clearance (O : AnchoredOutput seed) (i : ℕ)
    (hs : upperSide (canonicalWindows O) i = .top) :
    pushedTopRidge O i ((canonicalWindows O).first i) ⊆ firstTopNeighbourhood O i := by
  let w := canonicalWindows O
  let D := canonicalFit O i
  have hfm := ((canonical_selection O).1.2.2.1 i).1
  rintro x ⟨p,hp,rfl⟩
  let x := topSlice U D.b_pos D.b_le p
  have hfoot : foot U (Sum.inr p) = top (U : Set P) p := (boundaryCollar U).base_top p
  have hm : top (U : Set P) p ∉ tail w (w.middle i) :=
    fun h => hp.2 (e1a_nested_interior O hfm h)
  have hmP : Sum.inr p ∉ D.yToward ∪ D.qAway ∪ D.qToward := by
    intro h
    have hq := (D.upper_contained _ h collarZero D.upperClearance_pos).1
    change foot U (Sum.inr p) ∈ tail w (w.middle i) at hq
    rw [hfoot] at hq
    exact hm hq
  have hL : lowerSide (canonicalWindows O) i = .bottom := by
    rcases sides_opposite (canonicalWindows O) i with h | h
    · exact h.1
    · exact False.elim (by rw [hs] at h; exact (by decide : H1.Handle.Side.top ≠ .bottom) h.2)
  have hl : Sum.inr p ∉ D.yAway := by
    intro hp
    have h := D.yAway_side hp
    rw [hL] at h
    simp [endBases] at h
  have exclude {B : Set (P ⊕ U)} {hB : IsCompact B} (hh : Sum.inr p ∉ B) :
      x ∉ (D.triad B hB).carrier := by
    rintro ⟨q,hq,he⟩
    have he' : (boundaryCollar U).map q = (boundaryCollar U).map (Sum.inr p,D.depth) := he
    have h := congrArg Prod.fst ((boundaryCollar U).embedding.injective he')
    change q.1 = Sum.inr p at h
    exact hh (h ▸ hq.1)
  have hr₀ := exclude (hB := D.yAway_compact) hl
  have hr₁ := exclude (hB := D.yToward_compact) (fun h => hmP (Or.inl (Or.inl h)))
  have hr₂ := exclude (hB := D.qAway_compact) (fun h => hmP (Or.inl (Or.inr h)))
  have hr₃ := exclude (hB := D.qToward_compact) (fun h => hmP (Or.inr h))
  refine ⟨⟨⟨p.property,?_⟩,?_⟩,fun h => h.elim (fun h => h.elim hr₀ hr₁) (fun h => h.elim hr₂ hr₃)⟩
  · change level U x ∈ Ioo (1-3*D.b/4) 1
    rw [topSlice_level]
    exact ⟨by linarith [D.b_pos],by linarith [D.b_pos]⟩
  · change topPreimage D.b x ∉ tail w (w.middle i)
    rw [topSlice_read]
    exact hm

/-- The exact common top read of the actual Y and whole carrier. -/
theorem firstTop_carrier_read (O : AnchoredOutput seed) (i : ℕ) {f : W U → ℝ} {C : Set (W U)}
    (hf : EqOn f ((a3TailDepth O ((canonicalWindows O).first i)).value ∘ topPreimage (canonicalFit O i).b)
      (C ∩ topReadBand (canonicalFit O i).b)) {x : W U} (hx : x ∈ firstTopNeighbourhood O i) (hxC : x ∈ C) :
    let g := pushedInwardDepth O i .top
    (x ∈ (canonicalY O i).carrier ↔ 0 ≤ f x ∧ 0 ≤ g x) ∧
    (x ∈ (canonicalZ O i).carrier ↔ 0 ≤ f x ∧ 0 ≤ g x) := by
  let w := canonicalWindows O
  let D := canonicalFit O i
  let g := pushedInwardDepth O i .top
  have hmf := ((canonical_selection O).1.2.2.1 i).2.1.le
  have hxSl : x ∉ fittedSlabs O i := hx.2
  have hxR : topPreimage D.b x ∉ tail w (w.middle i) := hx.1.2
  have hxLo : 1-3*D.b/4 < level U x := hx.1.1.2.1
  have hdatum {S : Set (W U)} (hS : S ⊆ w.whole i)
      (hEq : topPreimage D.b x ∈ S ↔ topPreimage D.b x ∈ tail w (w.first i)) :
      (x ∈ range (fun y : S => D.track (1,⟨y.val,hS y.property⟩))) ↔ 0 ≤ f x ∧ 0 ≤ g x := by
    by_cases hg : 0 ≤ g x
    · have hBand : x ∈ topReadBand (U := U) D.b := ⟨hx.1.1.1,hxLo.le,by dsimp [g,pushedInwardDepth] at hg; linarith⟩
      rw [top_image_read D hS hBand,hEq,(a3TailDepth O (w.first i)).tail_iff]
      exact (iff_of_eq (congrArg (fun z : ℝ => 0 ≤ z) (hf ⟨hxC,hBand⟩).symm)).trans (and_iff_left hg).symm
    · have hnx : x ∉ range (fun y : S => D.track (1,⟨y.val,hS y.property⟩)) := by
        rintro ⟨y,hy⟩
        have ht := D.track_one_band ⟨⟨y.val,hS y.property⟩,hy⟩
        exact hg (sub_nonneg.2 ht.2)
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
