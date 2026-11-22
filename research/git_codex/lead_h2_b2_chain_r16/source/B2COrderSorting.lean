import B2CTradeIteration

noncomputable section
set_option autoImplicit false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z}

/-- Pairs in increasing height order whose indices are strictly decreasing. -/
def B2CInversions (S : MorseState D) : Set (W U × W U) :=
  {r | r.1 ∈ Crit S ∧ r.2 ∈ Crit S ∧ S.f r.1 < S.f r.2 ∧ Index S r.2 < Index S r.1}

theorem b2c_inversions_finite (S : MorseState D) : (B2CInversions S).Finite :=
  (S.critical.prod S.critical).subset (fun _ h => ⟨h.1, h.2.1⟩)

theorem b2c_no_inversions_iff_ordered (S : MorseState D) (hs : InjOn S.f (Crit S)) :
    B2CInversions S = ∅ ↔ Ordered S := by
  constructor
  · intro h p hp q hq hidx
    by_contra! ht
    have hne : S.f p ≠ S.f q := fun he => (lt_irrefl (Index S p)) (hs hp hq he ▸ hidx)
    have hIn : (q,p) ∈ B2CInversions S := ⟨hq, hp, ht.lt_of_ne (Ne.symm hne), hidx⟩
    rw [h] at hIn
    exact hIn
  · intro h
    exact eq_empty_iff_forall_notMem.mpr
      (fun r hr => (not_lt_of_ge hr.2.2.1.le) (h r.2 hr.2.1 r.1 hr.1 hr.2.2.2))

theorem b2c_exists_adjacent_inversion (S : MorseState D) (hn : (B2CInversions S).Nonempty) :
    ∃ p q, (p,q) ∈ B2CInversions S ∧ ∀ x ∈ Crit S, S.f x ∉ Ioo (S.f p) (S.f q) := by
  obtain ⟨⟨p,q⟩, hpq, hmin⟩ := Set.exists_min_image (B2CInversions S)
    (fun r => S.f r.2 - S.f r.1) (b2c_inversions_finite S) hn
  refine ⟨p, q, hpq, ?_⟩
  intro x hx hi
  by_cases hik : Index S x < Index S p
  · have hm := hmin (p,x) ⟨hpq.1, hx, hi.1, hik⟩
    dsimp at hm
    linarith [hi.2]
  · have hk : Index S q < Index S x := lt_of_lt_of_le hpq.2.2.2 (le_of_not_gt hik)
    have hm := hmin (x,q) ⟨hx, hpq.2.1, hi.2, hk⟩
    dsimp at hm
    linarith [hi.1]

/-- Separate tied critical heights while keeping the original critical points,
indices, and the fixed collar support. -/
def B2CSplitCriticalHeights (D : BoundaryData Z) : Prop :=
  ∀ S : MorseState D, ∃ T : MorseState D,
    Changes S T ∧ Crit T = Crit S ∧
      (∀ x ∈ Crit T, Index T x = Index S x) ∧ InjOn T.f (Crit T)

/-- One adjacent inverted pair changes height order. Comparisons with every
other critical point stay fixed, so no unrelated inversion is created. -/
def B2CAdjacentInversionSwap (D : BoundaryData Z) : Prop :=
  ∀ (S : MorseState D), InjOn S.f (Crit S) →
    ∀ p q, (p,q) ∈ B2CInversions S →
      (∀ x ∈ Crit S, S.f x ∉ Ioo (S.f p) (S.f q)) →
      ∃ T : MorseState D, Changes S T ∧ Crit T = Crit S ∧
        (∀ x ∈ Crit T, Index T x = Index S x) ∧ InjOn T.f (Crit T) ∧
        T.f q < T.f p ∧
        (∀ x ∈ Crit S, ∀ y ∈ Crit S, (x,y) ≠ (p,q) → (x,y) ≠ (q,p) →
          (T.f x < T.f y ↔ S.f x < S.f y))

private theorem b2c_inversion_sdiff {S T : MorseState D} {p q : W U}
    (h : (p,q) ∈ B2CInversions S) (hc : Crit T = Crit S)
    (hi : ∀ x ∈ Crit T, Index T x = Index S x) (hr : T.f q < T.f p)
    (hcomp : ∀ x ∈ Crit S, ∀ y ∈ Crit S, (x,y) ≠ (p,q) → (x,y) ≠ (q,p) →
      (T.f x < T.f y ↔ S.f x < S.f y)) :
    B2CInversions T = B2CInversions S \ {(p,q)} := by
  ext r
  rcases r with ⟨x,y⟩
  by_cases hxy : (x,y) = (p,q)
  · cases hxy
    simp only [mem_sdiff, mem_singleton_iff, not_true_eq_false, and_false, iff_false]
    exact fun hm => (not_lt_of_ge hr.le) hm.2.2.1
  by_cases hyx : (x,y) = (q,p)
  · cases hyx
    constructor
    · intro hm
      have hi' := hm.2.2.2
      rw [hi _ hm.1, hi _ hm.2.1] at hi'
      exact (not_lt_of_ge h.2.2.2.le hi').elim
    · intro hm
      exact (not_lt_of_ge h.2.2.1.le hm.1.2.2.1).elim
  constructor
  · intro hm
    have hx : x ∈ Crit S := hc ▸ hm.1
    have hy : y ∈ Crit S := hc ▸ hm.2.1
    have hidx := hm.2.2.2
    rw [hi _ hm.1, hi _ hm.2.1] at hidx
    exact ⟨⟨hx, hy, (hcomp _ hx _ hy hxy hyx).mp hm.2.2.1, hidx⟩, hxy⟩
  · intro hm
    have hx : x ∈ Crit T := hc.symm ▸ hm.1.1
    have hy : y ∈ Crit T := hc.symm ▸ hm.1.2.1
    exact ⟨hx, hy, (hcomp _ hm.1.1 _ hm.1.2.1 hxy hyx).mpr hm.1.2.2.1,
      by rw [hi _ hx, hi _ hy]; exact hm.1.2.2.2⟩

theorem b2c_order_of_adjacent_swaps (step : B2CAdjacentInversionSwap D)
    (S : MorseState D) (hs : InjOn S.f (Crit S)) :
    ∃ T : MorseState D, Changes S T ∧ Ordered T ∧ Crit T = Crit S ∧
      (∀ x ∈ Crit T, Index T x = Index S x) := by
  generalize hn : (B2CInversions S).ncard = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
      by_cases hempty : B2CInversions S = ∅
      · exact ⟨S, b2c_changes_refl S, (b2c_no_inversions_iff_ordered S hs).mp hempty,
          rfl, fun _ _ => rfl⟩
      have hnon := nonempty_iff_ne_empty.mpr hempty
      obtain ⟨p, q, hpair, hadj⟩ := b2c_exists_adjacent_inversion S hnon
      obtain ⟨T, hST, hc, hi, hinj, hrev, hcomp⟩ := step S hs p q hpair hadj
      have hdiff := b2c_inversion_sdiff hpair hc hi hrev hcomp
      have hlt : (B2CInversions T).ncard < n := by
        have hcount := ncard_sdiff_singleton_add_one hpair (b2c_inversions_finite S)
        rw [← hdiff, hn] at hcount
        omega
      obtain ⟨R, hTR, hR, hc', hi'⟩ := ih _ hlt T hinj rfl
      exact ⟨R, b2c_changes_trans hST hTR, hR, hc'.trans hc,
        fun x hx => (hi' x hx).trans (hi x (hc' ▸ hx))⟩

/-- The frozen ordering leaf follows from tied-height separation and the
single adjacent-inversion adapter. -/
theorem b2s2_of_split_and_adjacent (D : BoundaryData Z)
    (split : B2CSplitCriticalHeights D) (step : B2CAdjacentInversionSwap D) : B2S2 D := by
  intro S
  obtain ⟨T, hST, hc, hi, hinj⟩ := split S
  obtain ⟨R, hTR, hR, hc', hi'⟩ := b2c_order_of_adjacent_swaps step T hinj
  exact ⟨R, b2c_changes_trans hST hTR, hR, hc'.trans hc,
    fun x hx => (hi' x hx).trans (hi x (hc' ▸ hx))⟩

end Poincare4D.B2S
