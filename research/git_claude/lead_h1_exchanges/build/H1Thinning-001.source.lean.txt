import H1Band

/-!
# H1: the reindexing of the exchange step ("indexing the indexes", p. 440)

PROVED. A `LocalImprovement` (bands possibly overlapping) is thinned to a
`ProtectedTails` stage along an explicit parity-preserving subsequence, and the
per-tail invariants are carried along. No improvement is constructed.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem diff_eq_of_diff_eq {X : Type} {A A' B B' : Set X} (h : A \ B = A' \ B) (hB : B ⊆ B') :
    A \ B' = A' \ B' := by
  ext x
  constructor
  · rintro ⟨hx,hb⟩
    have hx' : x ∈ A \ B := ⟨hx, fun h' => hb (hB h')⟩
    rw [h] at hx'
    exact ⟨hx'.1, hb⟩
  · rintro ⟨hx,hb⟩
    have hx' : x ∈ A' \ B := ⟨hx, fun h' => hb (hB h')⟩
    rw [← h] at hx'
    exact ⟨hx'.1, hb⟩

theorem band_mono (R : OriginalRealization U) {a a' b b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') :
    band R a b ⊆ band R a' b' := fun _ hx =>
  ⟨lt_of_le_of_lt ((level_strictMono R).monotone ha) hx.1,
   lt_of_lt_of_le hx.2 ((level_strictMono R).monotone hb)⟩

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Only the parity of the index enters the invariants (through improvement 4). -/
theorem InvUpTo.congr_parity {k m n : ℕ} {A : Set (W U)} (h : m % 2 = n % 2)
    (H : InvUpTo k m A) : InvUpTo k n A := by
  unfold InvUpTo Inv4 at *
  rw [h] at H
  exact H

namespace LocalImprovement
variable {R : OriginalRealization U} {T : ProtectedTails R} (L : LocalImprovement T)

theorem sel_pos {n : ℕ} (hn : 0 < n) : 0 < L.sel n := lt_of_lt_of_le hn L.sel_strict.le_apply

/-- The new tails agree with ORIGINAL tails outside the new bands. -/
theorem outside_original {n : ℕ} (hn : 0 < n) :
    L.tail n \ band R (L.a n) (L.b n) =
      originalTail R (T.provenance.src (L.sel n)) \ band R (L.a n) (L.b n) := by
  rw [L.outside n hn]
  exact diff_eq_of_diff_eq (T.provenance.outside _ (L.sel_pos hn)) (band_mono R (L.a_le n) (L.le_b n))

/-- An index beyond which every new band starts at or above level `c`. -/
def bound (c : ℕ) : ℕ := Classical.choose (L.a_unbounded c)

theorem bound_spec (c n : ℕ) (h : L.bound c ≤ n) : c ≤ L.a n :=
  Classical.choose_spec (L.a_unbounded c) n h

/-- The explicit thinning subsequence: skip an even number of indices, far enough
that the next band starts above the end of the current one. -/
def idx (n : ℕ) : ℕ :=
  Nat.rec 0 (fun _ i => i + 1 + 2 * L.bound (L.b i + 1)) n

theorem idx_zero : L.idx 0 = 0 := rfl

theorem idx_succ (n : ℕ) :
    L.idx (n+1) = L.idx n + 1 + 2 * L.bound (L.b (L.idx n) + 1) := rfl

theorem idx_strict : StrictMono L.idx :=
  strictMono_nat_of_lt_succ fun n => by rw [L.idx_succ]; omega

theorem idx_parity (n : ℕ) : L.idx n % 2 = n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [L.idx_succ]; omega

theorem idx_pos {n : ℕ} (hn : 0 < n) : 0 < L.idx n := lt_of_lt_of_le hn L.idx_strict.le_apply

theorem b_lt_a (n : ℕ) : L.b (L.idx n) < L.a (L.idx (n+1)) := by
  have h := L.bound_spec (L.b (L.idx n) + 1) (L.idx (n+1)) (by rw [L.idx_succ]; omega)
  omega

/-- The thinned tails. -/
def thinTail : ℕ → Set (W U)
  | 0 => univ
  | n+1 => L.tail (L.idx (n+1))

theorem thinTail_pos {n : ℕ} (hn : 0 < n) : L.thinTail n = L.tail (L.idx n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rfl

/-- THE PROTECTED EXCHANGE STEP: a local improvement becomes a new protected stage. -/
def thin : ProtectedTails R where
  tail := L.thinTail
  zero := rfl
  closed n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact isClosed_univ
    · rw [L.thinTail_pos hn]; exact L.closed _ (L.idx_pos hn)
  provenance :=
    { src := fun n => T.provenance.src (L.sel (L.idx n))
      lo := fun n => L.a (L.idx n)
      hi := fun n => L.b (L.idx n)
      lo_lt := fun n => lt_of_le_of_lt (L.a_le _) (T.provenance.lo_lt _)
      lt_hi := fun n => lt_of_lt_of_le (T.provenance.lt_hi _) (L.le_b _)
      hi_lt := L.b_lt_a
      outside := fun n hn => by
        rw [L.thinTail_pos hn]; exact L.outside_original (L.idx_pos hn) }
  neat n hn := by rw [L.thinTail_pos hn]; exact L.neat _ (L.idx_pos hn)

/-- Protection: the invariants of the locally improved tails survive the thinning. -/
theorem thin_cumulative {k : ℕ} (h : ∀ n, 0 < n → InvUpTo k n (L.tail n)) :
    L.thin.Cumulative k := by
  intro n hn
  show InvUpTo k n (L.thinTail n)
  rw [L.thinTail_pos hn]
  exact (h _ (L.idx_pos hn)).congr_parity (L.idx_parity n)

end LocalImprovement
end Poincare4D.H1
