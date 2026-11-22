import H2LSharpSlabs
import H2LPushedCorner

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X A2XFit NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem landing_off_footprint {w : Windows O} {i : ℕ} (D : FittedPatches w i)
    {p : P} {B : Set (P ⊕ U)} {hc : IsCompact B} (hp : Sum.inl p ∉ B) :
    (boundaryCollar U).map (Sum.inl p,D.depth) ∉ (D.triad B hc).carrier := by
  rintro ⟨q,hq,he⟩
  have h := congrArg Prod.fst ((boundaryCollar U).embedding.injective he)
  change q.1 = Sum.inl p at h
  exact hp (h ▸ hq.1)

/-- A sharpened actual patch choice has room for the shared-cut correction
where the uncorrected accepted footprint interface recorded no clearance. -/
theorem sharp_bottom_gap (D : SharpFittedPatches (canonicalWindows O) 0)
    (p : P) (hp : bottom (U : Set P) p ∈ frontier
      (tail (canonicalWindows O) ((canonicalWindows O).middle 0))) :
    let x := (boundaryCollar U).map (Sum.inl p,D.toFittedPatches.depth)
    ∃ G : Set (W U), IsOpen G ∧ x ∈ G ∧ G ⊆ range (boundaryCollar U).map ∧
      Disjoint G (D.toFittedPatches.Yslabs.carrier ∪ D.toFittedPatches.Qslabs.carrier) := by
  let w := canonicalWindows O
  let D₀ := D.toFittedPatches
  let x := (boundaryCollar U).map (Sum.inl p,D₀.depth)
  let slab := D₀.Yslabs.carrier ∪ D₀.Qslabs.carrier
  have hfm : w.first 0 < w.middle 0 := ((canonical_selection O).1.2.2.1 0).1
  have hmid : bottom (U : Set P) p ∈ tail w (w.middle 0) :=
    (O.ends.raw.closed _).frontier_subset hp
  have hlo : bottom (U : Set P) p ∈ interior (tail w (w.first 0)) :=
    e1a_nested_interior O hfm hmid
  have hnot : Sum.inl p ∉ D.yAway := by
    intro h
    have hc := D.lower_clear (Sum.inl p) h
    have he : foot U (Sum.inl p) = bottom (U : Set P) p := (boundaryCollar U).base_bottom p
    rw [he] at hc
    rcases hc with h | h
    · exact h.2 hmid
    · exact h (interior_subset hlo)
  have htop : upperSide (canonicalWindows O) 0 = .top := by rw [upperSide,first_zero_of_e1R2 (canonical_selection O)]; decide
  have hn {B : Set (P ⊕ U)} (hB : B ⊆ endBases U .top) : Sum.inl p ∉ B := by
    intro h
    have ht := hB h
    simp [endBases] at ht
  have hYaway := landing_off_footprint D₀ (hc := D₀.yAway_compact) hnot
  have hYtoward := landing_off_footprint D₀ (hc := D₀.yToward_compact)
    (hn (by simpa only [htop] using D₀.yToward_side))
  have hQaway := landing_off_footprint D₀ (hc := D₀.qAway_compact)
    (hn (by simpa only [htop] using D₀.qAway_side))
  have hQtoward := landing_off_footprint D₀ (hc := D₀.qToward_compact)
    (hn (by simpa only [htop] using D₀.qToward_side))
  have hfree : x ∉ slab := fun hh => hh.elim
    (fun h => h.elim hYaway hYtoward) (fun h => h.elim hQaway hQtoward)
  have hcompact : IsCompact slab :=
    (D₀.Yslabs.away.compact.union D₀.Yslabs.toward.compact).union
      (D₀.Qslabs.away.compact.union D₀.Qslabs.toward.compact)
  have hlev : level U x = D₀.b/2 := by change 4*D₀.b/8 = D₀.b/2; ring
  let G := (level U) ⁻¹' Ioo (0:ℝ) (1/4) \ slab
  refine ⟨G,(isOpen_Ioo.preimage (continuous_level U)).sdiff hcompact.isClosed,
    ⟨?_,hfree⟩,?_,disjoint_sdiff_left⟩
  · change level U x ∈ Ioo (0:ℝ) (1/4)
    rw [hlev]
    exact ⟨by linarith [D₀.b_pos],by linarith [D₀.b_le]⟩
  · rw [range_boundaryCollar,range_bottomStrip]
    exact fun y hy => Or.inl (show level U y ≤ 1/4 from hy.1.2.le)

/-- Both the sharp patch choice and its actual shared ridge are inhabited
on the anchored H1 output. -/
theorem sharp_bottom_gap_at (O : AnchoredOutput seed) :
    ∃ (D : SharpFittedPatches (canonicalWindows O) 0) (p : P),
      bottom (U : Set P) p ∈ frontier (tail (canonicalWindows O) ((canonicalWindows O).middle 0)) ∧
      ∃ G : Set (W U), IsOpen G ∧
        (boundaryCollar U).map (Sum.inl p,D.toFittedPatches.depth) ∈ G ∧
        G ⊆ range (boundaryCollar U).map ∧
        Disjoint G (D.toFittedPatches.Yslabs.carrier ∪ D.toFittedPatches.Qslabs.carrier) := by
  obtain ⟨D⟩ := sharpFittedPatches_at O 0
  have hm := Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 0).1
  obtain ⟨x,hx,hb⟩ := positive_frontier_meets_side O .bottom hm
  obtain ⟨p,rfl⟩ := (show x ∈ range (bottom (U : Set P)) from hb)
  exact ⟨D,p,hx,sharp_bottom_gap D p hx⟩

end Poincare4D.H2L
