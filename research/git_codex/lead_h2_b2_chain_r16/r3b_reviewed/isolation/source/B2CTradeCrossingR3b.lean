import B2COrderedBandedTradeR3b
import B2CStandaloneTransferR3b
import B2SLiteralLocalBirth
import B2S5LiteralAssembly

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z} {A : AdmissibleInputR3 D}

/-- The local geometric output of one trade at the selected original index-1
point. The born index-2 point crosses that exact point, and the index-3 point
survives. Critical points and indices refer to states on the original collar. -/
structure B2CTradeCrossingR3b (S : AdmissibleState A) (p : W U) where
  born : AdmissibleState A
  change : Changes S.val born.val
  pair : NativePair born.val
  active : B2CActiveStripBand A born.val pair.strip
  crossing : OneCrossing pair
  upper : W U
  lower_eq : pair.p = p
  born_two_new : pair.q ∉ Crit S.val
  born_three_new : upper ∉ Crit S.val
  born_distinct : upper ≠ pair.q
  crit : Crit born.val = insert pair.q (insert upper (Crit S.val))
  index_three : Index born.val upper = 3
  old_index : ∀ x ∈ Crit S.val, Index born.val x = Index S.val x

/-- The geometric supplier left after the local birth, disk, ambient isotopy,
finite index bookkeeping and cancellation interface have been separated. -/
def B2CTradeCrossingSupplyR3b (A : AdmissibleInputR3 D) : Prop :=
  Pi1Data Z → ∀ (S : AdmissibleState A) (p : W U), Ordered S.val →
    Allowed S.val {k | 1 ≤ k} → p ∈ Crit S.val → Index S.val p = 1 →
      Nonempty (B2CTradeCrossingR3b S p)

private theorem critical_after_trade {S : AdmissibleState A} {p : W U}
    (G : B2CTradeCrossingR3b S p) (hp : p ∈ Crit S.val) {T : MorseState D}
    (hc : Crit T = Crit G.born.val \ {G.pair.p, G.pair.q}) :
    Crit T = insert G.upper (Crit S.val \ {p}) := by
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

private theorem critical_filter_after_trade {S : AdmissibleState A} {p : W U}
    (G : B2CTradeCrossingR3b S p) {T : MorseState D}
    (hc : Crit T = insert G.upper (Crit S.val \ {p}))
    (hi : ∀ x ∈ Crit T, Index T x = Index G.born.val x) (k : ℕ) :
    Crit T ∩ {x | Index T x = k} =
      (if k = 3 then {G.upper} else ∅) ∪ ((Crit S.val ∩ {x | Index S.val x = k}) \ {p}) := by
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

theorem ordered_banded_trade_of_crossingR3b
    (order : B2S2R3b A) (geom : B2CTradeCrossingSupplyR3b A) :
    B2COrderedBandedTradeSupplyR3b A := by
  intro hπ S hS hA hpos
  have hp : ∃ p, p ∈ Crit S.val ∧ Index S.val p = 1 := by
    by_contra! h
    exact (Nat.ne_of_gt hpos) ((b2c_countIndex_zero_iff S.val 1).mpr h)
  obtain ⟨p, hp, hp1⟩ := hp
  obtain ⟨G⟩ := geom hπ S p hS hA hp hp1
  obtain ⟨T, hBT, hc, hi⟩ := b2s7R3b_holds A G.born G.pair G.active G.crossing
  have hc' := critical_after_trade G hp hc
  have hfilter := critical_filter_after_trade G hc' hi
  have hTA : Allowed T.val {k | 1 ≤ k} := by
    intro x hx
    rcases mem_insert_iff.mp (hc' ▸ hx) with h | h
    · change 1 ≤ Index T.val x
      rw [hi x hx, h, G.index_three]
      decide
    · change 1 ≤ Index T.val x
      rw [hi x hx, G.old_index x h.1]
      exact hA x h.1
  obtain ⟨R, hTR, hR, hRc, hRi⟩ := order T
  refine ⟨R, b2c_changes_trans G.change (b2c_changes_trans hBT hTR),
    hR, allowed_of_reorder hRc hRi hTA, ?_, ?_, ?_⟩
  · rw [b2c_countIndex_reordered hRc hRi]
    unfold countIndex
    rw [hfilter 1]
    simp only [show (1 : ℕ) ≠ 3 by decide, ite_false, empty_union]
    exact ncard_sdiff_singleton_add_one ⟨hp, hp1⟩ (S.val.critical.subset inter_subset_left)
  · have hp3 : p ∉ Crit S.val ∩ {x | Index S.val x = 3} := by simp [hp1]
    rw [b2c_countIndex_reordered hRc hRi]
    unfold countIndex
    rw [hfilter 3, ite_eq_left rfl, sdiff_singleton_eq_self hp3, singleton_union]
    exact ncard_insert_of_notMem (fun h => G.born_three_new h.1)
      (S.val.critical.subset inter_subset_left)
  · intro k _ hk1 hk3
    have hpk : p ∉ Crit S.val ∩ {x | Index S.val x = k} := by
      intro h
      exact hk1 (h.2.symm.trans hp1)
    rw [b2c_countIndex_reordered hRc hRi]
    unfold countIndex
    rw [hfilter k, ite_eq_right hk3, empty_union, sdiff_singleton_eq_self hpk]

theorem b2s6R3b_of_trade_crossing
    (order : B2S2R3b A) (geom : B2CTradeCrossingSupplyR3b A) : B2S6R3b A :=
  b2s6R3b_of_ordered_banded_trade (ordered_banded_trade_of_crossingR3b order geom)

end Poincare4D.B2S.StandaloneR3b
