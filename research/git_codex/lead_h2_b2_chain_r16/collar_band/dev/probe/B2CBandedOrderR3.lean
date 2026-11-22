import B2CBandedMovesR3
import B2CBandedSplitR3
import B2CNativeWindowOrderR2
set_option autoImplicit false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z} (A : AdmissibleInputR3 D)

private theorem banded_inversion_sdiff {S T : MorseState D} {p q : W U}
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


variable [T2Space P] [SigmaCompactSpace (W U)]

theorem banded_adjacent_swap_of_cutoff
    (cut : B2CChunkBandCutoffSupply A) (S : AdmissibleState A)
    (hs : InjOn S.val.f (Crit S.val)) {p q : W U}
    (hpq : (p,q) ∈ B2CInversions S.val)
    (hadj : ∀ x ∈ Crit S.val, S.val.f x ∉ Ioo (S.val.f p) (S.val.f q)) :
    ∃ T : AdmissibleState A, Changes S.val T.val ∧ Crit T.val = Crit S.val ∧
      (∀ x ∈ Crit T.val, Index T.val x = Index S.val x) ∧ InjOn T.val.f (Crit T.val) ∧
      T.val.f q < T.val.f p ∧
      (∀ x ∈ Crit S.val, ∀ y ∈ Crit S.val, (x,y) ≠ (p,q) → (x,y) ≠ (q,p) →
        (T.val.f x < T.val.f y ↔ S.val.f x < S.val.f y)) := by
  obtain ⟨C,hA,hB⟩ := cut S hs p q hpq hadj
  obtain ⟨M,hband⟩ := banded_height_move_of_chunk_cutoff hs hpq S.property C hA hB
  obtain ⟨T,hST,he⟩ := rebuild_physical_height_state A.toAdmissibleInput
    M.toB2CPhysicalHeightUpdate (fun _ hx => state_critical_native_interior S.val hx)
  have hc : Crit T = Crit S.val := by
    ext x
    change (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel T.f x) ↔
      (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel S.val.f x)
    rw [he, M.crit]
  have hT : ∀ x ∈ Crit T, T.f x ∈ Ioo A.δ (1-A.δ) := by
    intro x hx
    rw [he]
    exact hband _ (hc ▸ hx)
  refine ⟨⟨T,hT⟩,hST,hc,?_,?_,?_,?_⟩
  · intro x hx
    change morseIndex nativeModel T.f x = Index S.val x
    rw [he]
    exact M.index x (hc ▸ hx)
  · simpa only [hc,he] using M.injective
  · simpa only [he] using M.swapped
  · simpa only [he] using M.other_comparisons

private theorem b2c_order_of_banded_adjacent_swaps (cut : B2CChunkBandCutoffSupply A)
    (S : AdmissibleState A) (hs : InjOn S.val.f (Crit S.val)) :
    ∃ T : AdmissibleState A, Changes S.val T.val ∧ Ordered T.val ∧ Crit T.val = Crit S.val ∧
      (∀ x ∈ Crit T.val, Index T.val x = Index S.val x) := by
  generalize hn : (B2CInversions S.val).ncard = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
      by_cases hempty : B2CInversions S.val = ∅
      · exact ⟨S, b2c_changes_refl S.val, (b2c_no_inversions_iff_ordered S.val hs).mp hempty,
          rfl, fun _ _ => rfl⟩
      have hnon := nonempty_iff_ne_empty.mpr hempty
      obtain ⟨p, q, hpair, hadj⟩ := b2c_exists_adjacent_inversion S.val hnon
      obtain ⟨T, hST, hc, hi, hinj, hrev, hcomp⟩ :=
        banded_adjacent_swap_of_cutoff A cut S hs hpair hadj
      have hdiff := banded_inversion_sdiff hpair hc hi hrev hcomp
      have hlt : (B2CInversions T.val).ncard < n := by
        have hcount := ncard_sdiff_singleton_add_one hpair (b2c_inversions_finite S.val)
        rw [← hdiff, hn] at hcount
        omega
      obtain ⟨R, hTR, hR, hc', hi'⟩ := ih _ hlt T hinj rfl
      exact ⟨R, b2c_changes_trans hST hTR, hR, hc'.trans hc,
        fun x hx => (hi' x hx).trans (hi x (hc' ▸ hx))⟩

theorem b2s2R3_of_chunk_cutoffs (cut : B2CChunkBandCutoffSupply A) : B2S2R3 A := by
  intro S
  obtain ⟨T,hST,hc,hi,hInj,hBand,_⟩ := split_banded_critical_heights A S.val S.property
    (fun _ hx => state_critical_native_interior S.val hx)
  obtain ⟨R,hTR,hOrd,hRc,hRi⟩ := b2c_order_of_banded_adjacent_swaps A cut ⟨T,hBand⟩ hInj
  exact ⟨R,b2c_changes_trans hST hTR,hOrd,hRc.trans hc,
    fun x hx => (hRi x hx).trans (hi x (hRc ▸ hx))⟩

theorem b2s2R3_of_literal_cutoffs (cut : B2CLiteralBandCutoffSupply A) : B2S2R3 A :=
  b2s2R3_of_chunk_cutoffs A (chunkBandCutoffSupply_of_literal cut)

end Poincare4D.B2S
