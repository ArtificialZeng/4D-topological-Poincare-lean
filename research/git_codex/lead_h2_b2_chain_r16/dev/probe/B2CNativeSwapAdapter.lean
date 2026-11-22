import B2COrderSorting

noncomputable section
set_option autoImplicit false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z}

/-- A window where the accepted original native swap can operate on the
literal frozen state. The open working strip is inside the marked room. -/
structure B2CNativeOrderWindow (S : MorseState D) (p q : W U) where
  bottomHeight : P → ℝ
  topHeight : U → ℝ
  original : OriginalMorseData U S.f bottomHeight topHeight
  a : ℝ
  b : ℝ
  a_nonneg : 0 ≤ a
  b_le_one : b ≤ 1
  hp : S.f p ∈ Ioo a b
  hq : S.f q ∈ Ioo a b
  room : S.f ⁻¹' Ioo a b ⊆ interior Z.carrier \ closure D.N
  bottom_regular : ∀ x, bottomHeight x ∈ Icc a b →
    ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) bottomHeight x
  top_regular : ∀ x, topHeight x ∈ Icc a b →
    ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) topHeight x

/-- A successfully swapped height before repackaging its descending field. -/
structure B2CNativeHeightMove (S : MorseState D) (p q : W U) where
  f : W U → ℝ
  smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f
  nondegenerate : ∀ x, IsCriticalPointAt nativeModel f x →
    IsNondegenerateCriticalPointAt nativeModel f x
  range : ∀ x ∈ Z.carrier, f x ∈ Icc 0 1
  K : Set (W U)
  compact : IsCompact K
  clear : K ⊆ interior Z.carrier \ closure D.N
  eq_off : EqOn f S.f Kᶜ
  crit : ∀ x, IsCriticalPointAt nativeModel f x ↔ IsCriticalPointAt nativeModel S.f x
  index : ∀ x ∈ Crit S, morseIndex nativeModel f x = Index S x
  injective : InjOn f (Crit S)
  swapped : f q < f p
  other_comparisons : ∀ x ∈ Crit S, ∀ y ∈ Crit S, (x,y) ≠ (p,q) → (x,y) ≠ (q,p) →
    (f x < f y ↔ S.f x < S.f y)

private theorem different_heights {S : MorseState D} (hinj : InjOn S.f (Crit S))
    {x y : W U} (hx : x ∈ Crit S) (hy : y ∈ Crit S) (hxy : x ≠ y) : S.f x ≠ S.f y :=
  fun h => hxy (hinj hx hy h)

variable [T2Space P]

theorem exists_native_height_move_with_physical {S : MorseState D} (hinj : InjOn S.f (Crit S))
    {p q : W U} (hinv : (p,q) ∈ B2CInversions S)
    (hadj : ∀ x ∈ Crit S, S.f x ∉ Ioo (S.f p) (S.f q))
    (Wn : B2CNativeOrderWindow S p q) :
    ∃ M : B2CNativeHeightMove S p q, ∀ x ∈ M.K, nativeModel.IsInteriorPoint x := by
  have hp : p ∈ Crit S := hinv.1
  have hq : q ∈ Crit S := hinv.2.1
  have hpq : S.f p < S.f q := hinv.2.2.1
  have hcarrier {x : W U} (hx : S.f x ∈ Ioo Wn.a Wn.b) : x ∈ Z.carrier :=
    interior_subset (Wn.room hx).1
  have hwin : InjOn S.f {x | S.f x ∈ Ioo Wn.a Wn.b ∧ IsCriticalPointAt nativeModel S.f x} :=
    fun x hx y hy h => hinj ⟨hcarrier hx.1, hx.2⟩ ⟨hcarrier hy.1, hy.2⟩ h
  obtain ⟨g, G, K, hK, hKs, hPhysical, heq, hmod, hcrit, hidx, hgp, hqp, hqBand,
    hothers, hgWindow, hpreceding, _, _, _⟩ := exists_original_native_relative_swap Wn.original hwin
      Wn.bottom_regular Wn.top_regular Wn.hp Wn.hq hp.2 hq.2 hpq
      (fun x hx hc => hadj x ⟨hcarrier hx, hc⟩) hinv.2.2.2
  have hgOthers {x : W U} (hx : x ∈ Crit S) (hxq : x ≠ q) : g x = S.f x :=
    hothers x hx.2 hxq
  have hmove : g q < g p := hgp ▸ hqp
  have hright (x : W U) (hx : x ∈ Crit S) (hxp : x ≠ p) (hxq : x ≠ q) :
      g q < g x ↔ S.f q < S.f x := by
    rw [hgOthers hx hxq]
    refine ⟨fun hglt => ?_, fun h => hqp.trans (hpq.trans h)⟩
    by_cases hxBand : S.f x ∈ Ioo Wn.a Wn.b
    · have hp_le := hpreceding x hxBand hx.2 hglt
      have hp_lt := lt_of_le_of_ne hp_le (different_heights hinj hx hp hxp).symm
      have hq_le : S.f q ≤ S.f x := le_of_not_gt (fun hxlt => hadj x hx ⟨hp_lt, hxlt⟩)
      exact lt_of_le_of_ne hq_le (different_heights hinj hx hq hxq).symm
    · have hxb : Wn.b ≤ S.f x :=
        le_of_not_gt (fun h => hxBand ⟨hqBand.1.trans hglt, h⟩)
      exact Wn.hq.2.trans_le hxb
  have hginj : InjOn g (Crit S) := by
    intro x hx y hy he
    by_cases hxq : x = q
    · subst x
      exact hgWindow ⟨hqBand, (hcrit q).2 hq.2⟩
        ⟨he ▸ hqBand, (hcrit y).2 hy.2⟩ he
    by_cases hyq : y = q
    · subst y
      exact hgWindow ⟨he.symm ▸ hqBand, (hcrit x).2 hx.2⟩
        ⟨hqBand, (hcrit q).2 hq.2⟩ he
    exact hinj hx hy ((hgOthers hx hxq).symm.trans (he.trans (hgOthers hy hyq)))
  have hleft (x : W U) (hx : x ∈ Crit S) (hxp : x ≠ p) (hxq : x ≠ q) :
      g x < g q ↔ S.f x < S.f q := by
    have hn : g q ≠ g x := fun h => hxq (hginj hq hx h).symm
    have hn' := different_heights hinj hq hx hxq.symm
    rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq,
      or_iff_left hn, or_iff_left hn', hright x hx hxp hxq]
  refine ⟨{
    f := g
    smooth := G.smooth
    nondegenerate := G.morse
    range := ?_
    K := K
    compact := hK
    clear := hKs.trans Wn.room
    eq_off := heq
    crit := hcrit
    index := fun x hx => hidx x hx.2
    injective := hginj
    swapped := hmove
    other_comparisons := ?_
  }, hPhysical⟩
  · intro x hx
    by_cases h : S.f x ∈ Ioo Wn.a Wn.b
    · have hr := hmod.mapsTo h
      exact ⟨Wn.a_nonneg.trans hr.1.le, hr.2.le.trans Wn.b_le_one⟩
    · rw [hmod.eqOn h]
      exact S.range x hx
  · intro x hx y hy hxy hyx
    by_cases hxq : x = q
    · subst x
      by_cases h : y = q
      · subst y; simp
      exact hright y hy (fun hy' => hyx (by rw [hy'])) h
    by_cases hyq : y = q
    · subst y
      exact hleft x hx (fun hx' => hxy (by rw [hx'])) hxq
    rw [hgOthers hx hxq, hgOthers hy hyq]

theorem exists_native_height_move {S : MorseState D} (hinj : InjOn S.f (Crit S))
    {p q : W U} (hinv : (p,q) ∈ B2CInversions S)
    (hadj : ∀ x ∈ Crit S, S.f x ∉ Ioo (S.f p) (S.f q))
    (Wn : B2CNativeOrderWindow S p q) : Nonempty (B2CNativeHeightMove S p q) := by
  obtain ⟨M,_⟩ := exists_native_height_move_with_physical hinj hinv hadj Wn
  exact ⟨M⟩

/-- The missing native-data adapter on arbitrary frozen states. -/
def B2CNativeWindowSupply (D : BoundaryData Z) : Prop :=
  ∀ (S : MorseState D), InjOn S.f (Crit S) →
    ∀ p q, (p,q) ∈ B2CInversions S →
      (∀ x ∈ Crit S, S.f x ∉ Ioo (S.f p) (S.f q)) →
      Nonempty (B2CNativeOrderWindow S p q)

/-- Rebuild the normalized Morse field on the new height with joint support
away from the original marked collar. -/
def B2CNativeMoveStateSupply (D : BoundaryData Z) : Prop :=
  ∀ (S : MorseState D) (p q : W U) (M : B2CNativeHeightMove S p q),
    ∃ T : MorseState D, Changes S T ∧ T.f = M.f

theorem b2c_adjacent_of_native_suppliers (D : BoundaryData Z)
    (win : B2CNativeWindowSupply D) (rebuild : B2CNativeMoveStateSupply D) :
    B2CAdjacentInversionSwap D := by
  intro S hinj p q hinv hadj
  obtain ⟨A⟩ := win S hinj p q hinv hadj
  obtain ⟨M⟩ := exists_native_height_move hinj hinv hadj A
  obtain ⟨T, hST, he⟩ := rebuild S p q M
  have hc : Crit T = Crit S := by
    ext x
    change (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel T.f x) ↔
      (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel S.f x)
    rw [he, M.crit]
  refine ⟨T, hST, hc, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change morseIndex nativeModel T.f x = Index S x
    rw [he]
    exact M.index x (hc ▸ hx)
  · rw [he, hc]
    exact M.injective
  · rw [he]
    exact M.swapped
  · rw [he]
    exact M.other_comparisons

theorem b2s2_of_native_suppliers (D : BoundaryData Z)
    (split : B2CSplitCriticalHeights D) (win : B2CNativeWindowSupply D)
    (rebuild : B2CNativeMoveStateSupply D) : B2S2 D :=
  b2s2_of_split_and_adjacent D split (b2c_adjacent_of_native_suppliers D win rebuild)

end Poincare4D.B2S
