import B2CTradeIteration

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z}

/-- The local geometric output of one trade at the selected original index-1
point. The born index-2 point crosses that exact point, and the index-3 point
survives. Critical points and indices refer to states on the original collar. -/
structure B2CTradeCrossing (S : MorseState D) (p : W U) where
  born : MorseState D
  change : Changes S born
  pair : NativePair born
  crossing : OneCrossing pair
  upper : W U
  lower_eq : pair.p = p
  born_two_new : pair.q ∉ Crit S
  born_three_new : upper ∉ Crit S
  born_distinct : upper ≠ pair.q
  crit : Crit born = insert pair.q (insert upper (Crit S))
  index_three : Index born upper = 3
  old_index : ∀ x ∈ Crit S, Index born x = Index S x

/-- The geometric supplier left after the local birth, disk, ambient isotopy,
finite index bookkeeping and cancellation interface have been separated. -/
def B2CTradeCrossingSupply (D : BoundaryData Z) : Prop :=
  B2S4 → B2S5 → Pi1Data Z → ∀ (S : MorseState D) (p : W U), Ordered S →
    Allowed S {k | 1 ≤ k} → p ∈ Crit S → Index S p = 1 →
      Nonempty (B2CTradeCrossing S p)

private theorem critical_after_trade {S : MorseState D} {p : W U}
    (G : B2CTradeCrossing S p) (hp : p ∈ Crit S) {T : MorseState D}
    (hc : Crit T = Crit G.born \ {G.pair.p, G.pair.q}) :
    Crit T = insert G.upper (Crit S \ {p}) := by
  have hur : G.upper ≠ p := fun h => G.born_three_new (h.symm ▸ hp)
  rw [hc, G.crit, G.lower_eq]
  ext x
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨h | h | h, hp, hq⟩
    · exact (hq h).elim
    · exact Or.inl h
    · exact Or.inr ⟨h, hp⟩
  · rintro (rfl | ⟨h, hp⟩)
    · exact ⟨Or.inr (Or.inl rfl), hur, G.born_distinct⟩
    · exact ⟨Or.inr (Or.inr h), hp, fun hq => G.born_two_new (hq ▸ h)⟩

private theorem critical_filter_after_trade {S : MorseState D} {p : W U}
    (G : B2CTradeCrossing S p) {T : MorseState D}
    (hc : Crit T = insert G.upper (Crit S \ {p}))
    (hi : ∀ x ∈ Crit T, Index T x = Index G.born x) (k : ℕ) :
    Crit T ∩ {x | Index T x = k} =
      (if k = 3 then {G.upper} else ∅) ∪ ((Crit S ∩ {x | Index S x = k}) \ {p}) := by
  have hur : G.upper ∈ Crit T := hc.symm ▸ mem_insert _ _
  have h3 : Index T G.upper = 3 := (hi _ hur).trans G.index_three
  ext x
  constructor
  · rintro ⟨hx, hidx⟩
    rcases mem_insert_iff.mp (hc ▸ hx) with h | h
    · subst x
      have hidx' : Index T G.upper = k := hidx
      exact Or.inl (by simp [hidx'.symm.trans h3])
    · exact Or.inr ⟨⟨h.1, (G.old_index x h.1).symm.trans ((hi x hx).symm.trans hidx)⟩, h.2⟩
  · intro hx
    rcases hx with h | h
    · by_cases hk : k = 3
      · subst k
        have he : x = G.upper := by simpa using h
        exact he ▸ ⟨hur, h3⟩
      · simp [hk] at h
    · have hxT : x ∈ Crit T := hc.symm ▸ mem_insert_of_mem _ ⟨h.1.1, h.2⟩
      exact ⟨hxT, (hi x hxT).trans ((G.old_index x h.1.1).trans h.1.2)⟩

theorem ordered_one_trade_of_geometry (D : BoundaryData Z)
    (order : B2S2 D) (geom : B2CTradeCrossingSupply D) : B2COrderedOneTrade D := by
  intro cancel hπ S hS hA hpos
  have hp : ∃ p, p ∈ Crit S ∧ Index S p = 1 := by
    by_contra! h
    exact (Nat.ne_of_gt hpos) ((b2c_countIndex_zero_iff S 1).mpr h)
  obtain ⟨p, hp, hp1⟩ := hp
  obtain ⟨G⟩ := geom literal_b2s4 b2s5_holds hπ S p hS hA hp hp1
  obtain ⟨T, hBT, hc, hi⟩ := cancel G.born G.pair G.crossing
  have hc' := critical_after_trade G hp hc
  have hfilter := critical_filter_after_trade G hc' hi
  have hTA : Allowed T {k | 1 ≤ k} := by
    intro x hx
    rcases mem_insert_iff.mp (hc' ▸ hx) with h | h
    · change 1 ≤ Index T x
      rw [hi x hx, h, G.index_three]
      decide
    · change 1 ≤ Index T x
      rw [hi x hx, G.old_index x h.1]
      exact hA x h.1
  obtain ⟨R, hTR, hR, hRc, hRi⟩ := order T
  refine ⟨R, b2c_changes_trans G.change (b2c_changes_trans hBT hTR),
    hR, allowed_of_reorder hRc hRi hTA, ?_, ?_, ?_⟩
  · rw [b2c_countIndex_reordered hRc hRi]
    unfold countIndex
    rw [hfilter 1]
    simp only [show (1 : ℕ) ≠ 3 by decide, ite_false, empty_union]
    exact ncard_sdiff_singleton_add_one ⟨hp, hp1⟩ (S.critical.subset inter_subset_left)
  · have hp3 : p ∉ Crit S ∩ {x | Index S x = 3} := by simp [hp1]
    rw [b2c_countIndex_reordered hRc hRi]
    unfold countIndex
    rw [hfilter 3, ite_eq_left rfl, sdiff_singleton_eq_self hp3, singleton_union]
    exact ncard_insert_of_notMem (fun h => G.born_three_new h.1)
      (S.critical.subset inter_subset_left)
  · intro k _ hk1 hk3
    have hpk : p ∉ Crit S ∩ {x | Index S x = k} := by
      intro h
      exact hk1 (h.2.symm.trans hp1)
    rw [b2c_countIndex_reordered hRc hRi]
    unfold countIndex
    rw [hfilter k, ite_eq_right hk3, empty_union, sdiff_singleton_eq_self hpk]

/-- With the frozen ordering producer and one literal birth/crossing supplier,
the original handle-trading statement follows. Birth and isotopy are known. -/
theorem b2s6_of_ordering_and_crossing_supply (D : BoundaryData Z)
    (order : B2S2 D) (geom : B2CTradeCrossingSupply D) : B2S6 D :=
  b2s6_of_ordered_one_trade D (ordered_one_trade_of_geometry D order geom)

end Poincare4D.B2S
