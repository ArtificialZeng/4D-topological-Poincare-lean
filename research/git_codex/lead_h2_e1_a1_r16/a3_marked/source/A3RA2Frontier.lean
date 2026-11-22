import A3RA2Seam

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open NativeComparisonTransport
open H1.Handle (sideSet)
open A2X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}

private theorem qSlabs_high (D : FittedPatches w i) (htop : upperSide w i = .top) :
    D.Qslabs.carrier ⊆ (level U) ⁻¹' Ici (3/4 : ℝ) := by
  have hh (B : Set (P ⊕ U)) (hB : B ⊆ endBases U .top) (hc : IsCompact B) :
      (D.triad B hc).carrier ⊆ (level U) ⁻¹' Ici (3/4 : ℝ) := by
    rintro _ ⟨⟨m,a⟩,⟨hm,_⟩,rfl⟩
    change (3/4 : ℝ) ≤ level U ((boundaryCollar U).map (m,a))
    rw [level_of_footprint (hB hm)]
    linarith [a.property.2]
  exact union_subset
    (hh D.qAway (by simpa only [htop] using D.qAway_side) D.qAway_compact)
    (hh D.qToward (by simpa only [htop] using D.qToward_side) D.qToward_compact)

private theorem qPlus_marks_in_slabs (D : FittedPatches w i)
    (hfm : w.first i ≤ w.middle i) :
    (D.Qplus hfm).boundary ⊆ D.Qslabs.carrier := by
  let B := D.triad (D.qAway ∪ D.qToward) (D.qAway_compact.union D.qToward_compact)
  change B.boundary ⊆ D.Qslabs.carrier
  have hbc : B.carrier = D.Qslabs.carrier :=
    D.triad_union_carrier D.qAway D.qToward D.qAway_compact D.qToward_compact
  rw [← hbc,B.boundary_eq]
  exact union_subset (union_subset B.lower_in B.side_in) B.upper_in

private theorem qPlus_bottom_probe (D : FittedPatches w i)
    (hfm : w.first i ≤ w.middle i) (htop : upperSide w i = .top) (p : P) :
    (boundaryCollar U).map (Sum.inl p,D.depth) ∈ (D.Qplus hfm).carrier ↔
      bottom (U : Set P) p ∈ w.Q i := by
  let x := (boundaryCollar U).map (Sum.inl p,D.depth)
  have hx : level U x = D.b/2 := by change 4*D.b/8 = D.b/2; ring
  rw [D.Qplus_carrier hfm]
  constructor
  · rintro (⟨y,hy⟩ | hy)
    · have heq : D.track (1,⟨y.val,forward_Q_in_whole i hfm y.property⟩) = x := hy
      have hcoord : y.val.val.1 = p := congrArg (fun z : W U => z.val.1) heq
      have hlev := congrArg (level U) heq
      rw [show D.track = compactTrack D.b_pos D.b_le D.cutoff_lo D.cutoff_lt from rfl,
        compactTrack_level,hx] at hlev
      have hlev' : squeeze D.b (1-D.b) (level U y.val) = D.b/2 := by
        change (1-1) * level U y.val + (1:ℝ) * squeeze D.b (1-D.b) (level U y.val) = D.b/2 at hlev
        simpa only [sub_self,zero_mul,one_mul,zero_add] using hlev
      have h0 : level U y.val = 0 := (squeeze_strict _ _).injective
        (hlev'.trans (squeeze_zero D.b_pos.le (by linarith [D.b_le])).symm)
      have he : y.val = bottom (U : Set P) p :=
        Subtype.ext (Prod.ext hcoord (Subtype.ext h0))
      exact he ▸ y.property
    · have hh := qSlabs_high D htop hy
      change (3/4 : ℝ) ≤ level U x at hh
      rw [hx] at hh
      linarith [D.b_le]
  · intro hp
    left
    refine ⟨⟨bottom (U : Set P) p,hp⟩,?_⟩
    have hfoot : foot U (Sum.inl p) = bottom (U : Set P) p := (boundaryCollar U).base_bottom p
    have he := D.track_at_foot (m := Sum.inl p)
      (forward_Q_in_whole i hfm (show foot U (Sum.inl p) ∈ w.Q i by rwa [hfoot]))
    change D.track (1,⟨bottom (U : Set P) p,forward_Q_in_whole i hfm hp⟩) = x
    exact (congrArg (fun y : w.whole i => D.track (1,y)) (Subtype.ext hfoot.symm)).trans he

/-- Pull back the enlarged Qplus along the pushed actual bottom end.
Its frontier includes a point at height b/2, below every standalone mark. -/
theorem actualQplus_unmarked_frontier (h : E1SelectionR2 w) :
    (frontier ((a2Layout h).Qplus 0).carrier \ ((a2Layout h).Qplus 0).boundary).Nonempty := by
  let D := fittedAt h 0
  let hfm := (h.1.2.2.1 0).1.le
  let Z := D.Qplus hfm
  have htop : upperSide w 0 = .top := by rw [upperSide,first_zero_of_e1R2 h]; decide
  let k : W U → W U := fun y => (boundaryCollar U).map (Sum.inl y.val.1,D.depth)
  let K := k '' sideSet U .bottom
  have hk : Continuous k := (boundaryCollar U).map.continuous.comp
    ((continuous_inl.comp (continuous_fst.comp continuous_subtype_val)).prodMk continuous_const)
  have hK : IsPreconnected K := (side_preconnected seed .bottom).image k hk.continuousOn
  have hKlevel : ∀ x ∈ K, level U x = D.b/2 := by
    rintro _ ⟨p,_,rfl⟩
    change 4*D.b/8 = D.b/2
    ring
  have hlt := (h.1.2.2.1 0).2.1
  obtain ⟨y,⟨p,rfl⟩,hy⟩ := side_meets_open_shell O .bottom hlt
  have hyQ : bottom (U : Set P) p ∈ w.Q 0 := ⟨interior_subset hy.1,fun hx => hy.2 (interior_subset hx)⟩
  have hm : 0 < w.middle 0 := Nat.zero_lt_of_lt (h.1.2.2.1 0).1
  obtain ⟨z,⟨q,rfl⟩,hz⟩ := side_exterior_of_positive_tail O .bottom hm
  have good : k (bottom (U : Set P) p) ∈ K ∩ Z.carrier :=
    ⟨⟨_,mem_range_self p,rfl⟩,(qPlus_bottom_probe D hfm htop p).2 hyQ⟩
  have bad : k (bottom (U : Set P) q) ∈ K ∩ Z.carrierᶜ := by
    refine ⟨⟨_,mem_range_self q,rfl⟩,?_⟩
    exact fun hx => hz ((qPlus_bottom_probe D hfm htop q).1 hx).1
  have hfront : (K ∩ frontier Z.carrier).Nonempty := by
    by_contra hh
    have hcover : K ⊆ interior Z.carrier ∪ Z.carrierᶜ := by
      intro x hx
      by_cases hxC : x ∈ Z.carrier
      · left
        by_contra hi
        exact hh ⟨x,hx,subset_closure hxC,hi⟩
      · exact Or.inr hxC
    have hint : (K ∩ interior Z.carrier).Nonempty := by
      refine ⟨_,good.1,?_⟩
      exact (hcover good.1).resolve_right (fun hx => hx good.2)
    obtain ⟨x,hx,hi,hout⟩ := hK _ _ isOpen_interior Z.compact.isClosed.isOpen_compl hcover hint ⟨_,bad⟩
    exact hout (interior_subset hi)
  obtain ⟨x,hx,hf⟩ := hfront
  refine ⟨x,hf,?_⟩
  intro hmark
  have hh := qSlabs_high D htop (qPlus_marks_in_slabs D hfm hmark)
  change (3/4 : ℝ) ≤ level U x at hh
  rw [hKlevel x hx] at hh
  linarith [D.b_le]

theorem actualA2_no_A3_frontier (h : E1SelectionR2 w) :
    ¬ frontier ((a2Layout h).Qplus 0).carrier ⊆ ((a2Layout h).Qplus 0).boundary := by
  obtain ⟨x,hf,hn⟩ := actualQplus_unmarked_frontier h
  exact fun hp => hn (hp hf)

end Poincare4D.H2F
