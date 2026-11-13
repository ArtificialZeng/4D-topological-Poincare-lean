import H1Thinning
import H1NeatPiece

/-! REVIEWER checks (LEAD-CL-REVIEW-H1). No placeholders, no new axioms. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.RevH1
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- On a manifold modelled on `Euclidean4` (no boundary), a local minimum is critical. -/
theorem mfderiv_eq_zero_of_isLocalMin {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
    (g : M → ℝ) (p : M) (h : IsLocalMin g p) : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ) g p = 0 := by
  by_cases hd : MDifferentiableAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) g p
  · have H := hd.hasMFDerivAt.2
    simp only [modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ] at H
    have ht : Tendsto (extChartAt 𝓘(ℝ,Euclidean4) p).symm
        (𝓝 (extChartAt 𝓘(ℝ,Euclidean4) p p)) (𝓝 p) := by
      have := continuousAt_extChartAt_symm (I := 𝓘(ℝ,Euclidean4)) p
      rwa [ContinuousAt, extChartAt_to_inv] at this
    have h' : IsMinFilter g (𝓝 p)
        ((extChartAt 𝓘(ℝ,Euclidean4) p).symm (extChartAt 𝓘(ℝ,Euclidean4) p p)) := by
      rw [extChartAt_to_inv]; exact h
    have hmin : IsLocalMin (g ∘ (extChartAt 𝓘(ℝ,Euclidean4) p).symm)
        (extChartAt 𝓘(ℝ,Euclidean4) p p) := h'.comp_of_tendsto ht
    have hw : writtenInExtChartAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) p g =
        g ∘ (extChartAt 𝓘(ℝ,Euclidean4) p).symm := by
      funext y; simp [writtenInExtChartAt]
    rw [hw] at H
    exact hmin.hasFDerivAt_eq_zero H
  · exact mfderiv_zero_of_not_mdifferentiableAt hd


/-- Q2, bottom stratum: the bottom regularity field gives a descending direction
INSIDE `W U` (along `bottom`), so every bottom point of the level is a frontier point. -/
theorem bottom_mem_frontier {A : Set (W U)} (N : NeatFrontier U A) (p : P)
    (hp : N.ρ (bottom (U : Set P) p) = N.c) : bottom (U : Set P) p ∈ frontier A := by
  refine ⟨subset_closure (by rw [N.eq]; exact hp.ge), fun hint => N.bottom_regular p hp ?_⟩
  unfold Morse.IsCriticalPointAt
  apply mfderiv_eq_zero_of_isLocalMin
  have hev : ∀ᶠ q in 𝓝 p, bottom (U : Set P) q ∈ interior A :=
    (bottom (U : Set P)).continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
  filter_upwards [hev] with q hq
  have hq' := interior_subset hq
  rw [N.eq] at hq'
  show N.ρ (bottom (U : Set P) p) ≤ N.ρ (bottom (U : Set P) q)
  rw [hp]; exact hq'

/-- Q2, top stratum, same argument along `top`. -/
theorem top_mem_frontier {A : Set (W U)} (N : NeatFrontier U A) (u : U)
    (hu : N.ρ (top (U : Set P) u) = N.c) : top (U : Set P) u ∈ frontier A := by
  refine ⟨subset_closure (by rw [N.eq]; exact hu.ge), fun hint => N.top_regular u hu ?_⟩
  unfold Morse.IsCriticalPointAt
  apply mfderiv_eq_zero_of_isLocalMin
  have hev : ∀ᶠ q in 𝓝 u, top (U : Set P) q ∈ interior A :=
    (top (U : Set P)).continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
  filter_upwards [hev] with q hq
  have hq' := interior_subset hq
  rw [N.eq] at hq'
  show N.ρ (top (U : Set P) u) ≤ N.ρ (top (U : Set P) q)
  rw [hu]; exact hq'

/-! ### Q3: band provenance is exactly a level sandwich; `src` is decorative -/

theorem outside_iff (R : OriginalRealization U) {A : Set (W U)} {a s b : ℕ} (has : a < s) (hsb : s < b) :
    A \ band R a b = originalTail R s \ band R a b ↔
      (A ⊆ {x | R.inputs.level a < R.function x} ∧ {x | R.inputs.level b ≤ R.function x} ⊆ A) := by
  have h1 := level_strictMono R has
  have h2 := level_strictMono R hsb
  have key : originalTail R s \ band R a b = {x | R.inputs.level b ≤ R.function x} := by
    ext x
    simp only [originalTail, band, mem_diff, mem_setOf_eq, not_and, not_lt]
    constructor
    · rintro ⟨hx, hb⟩; exact hb (lt_of_lt_of_le h1 hx)
    · intro hx; exact ⟨le_trans h2.le hx, fun _ => hx⟩
  rw [key]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_contra hlt
      have hlt' : R.function x ≤ R.inputs.level a := not_lt.mp hlt
      have hm : x ∈ A \ band R a b := ⟨hx, fun hb => hlt hb.1⟩
      rw [h] at hm
      exact absurd (lt_of_lt_of_le (h1.trans h2) hm) (not_lt.mpr hlt')
    · have hm : x ∈ ({x | R.inputs.level b ≤ R.function x} : Set (W U)) := hx
      rw [← h] at hm
      exact hm.1
  · rintro ⟨hlo, hhi⟩
    ext x
    constructor
    · rintro ⟨hx, hb⟩
      simp only [band, mem_setOf_eq, not_and, not_lt] at hb
      exact hb (hlo hx)
    · intro hx
      exact ⟨hhi hx, fun hb => absurd hb.2 (not_lt.mpr hx)⟩

/-! ### Q1: the input stage of `improveTarget` is bookkeeping only -/

/-- Any closed neat sets sandwiched between the levels `a n ≤ lo (sel n)` and
`b n ≥ hi (sel n)` form a `LocalImprovement T`, whatever the tails of `T` are. -/
def ofSandwich {R : OriginalRealization U} (T : ProtectedTails R) (sel : ℕ → ℕ)
    (hs : StrictMono sel) (hp : ∀ n, sel n % 2 = n % 2) (A : ℕ → Set (W U)) (a b : ℕ → ℕ)
    (ha : ∀ n, a n ≤ T.provenance.lo (sel n)) (hb : ∀ n, T.provenance.hi (sel n) ≤ b n)
    (hu : ∀ c, ∃ N, ∀ n, N ≤ n → c ≤ a n) (hc : ∀ n, 0 < n → IsClosed (A n))
    (hN : ∀ n, 0 < n → NeatFrontier U (A n))
    (hlo : ∀ n, 0 < n → A n ⊆ {x | R.inputs.level (a n) < R.function x})
    (hhi : ∀ n, 0 < n → {x | R.inputs.level (b n) ≤ R.function x} ⊆ A n) :
    LocalImprovement T where
  sel := sel
  sel_strict := hs
  sel_parity := hp
  tail := A
  a := a
  b := b
  a_le := ha
  le_b := hb
  a_unbounded := hu
  closed := hc
  neat := hN
  outside n hn := by
    have hpos : 0 < sel n := lt_of_lt_of_le hn hs.le_apply
    rw [diff_eq_of_diff_eq (T.provenance.outside _ hpos) (band_mono R (ha n) (hb n))]
    exact (outside_iff R (lt_of_le_of_lt (ha n) (T.provenance.lo_lt _))
      (lt_of_lt_of_le (T.provenance.lt_hi _) (hb n))).mpr ⟨hlo n hn, hhi n hn⟩

/-- `improveTarget R k` follows from a statement that mentions NO stage: deep closed
neat sandwiched sets with the first k+1 invariants. The `Cumulative k` hypothesis
and the input tails may be ignored by a prover (they may also be used). -/
theorem improveTarget_of_stageFree (R : OriginalRealization U) (k : ℕ)
    (H : ∀ lo hi n : ℕ, 0 < n → lo < hi → ∃ A : Set (W U), ∃ b, hi ≤ b ∧ IsClosed A ∧
      Nonempty (NeatFrontier U A) ∧ A ⊆ {x | R.inputs.level lo < R.function x} ∧
      {x | R.inputs.level b ≤ R.function x} ⊆ A ∧ InvUpTo (k+1) n A) :
    improveTarget R k := by
  intro T _
  have H' : ∀ n, ∃ A : Set (W U), ∃ b, T.provenance.hi n ≤ b ∧ (0 < n → (IsClosed A ∧
      Nonempty (NeatFrontier U A) ∧ A ⊆ {x | R.inputs.level (T.provenance.lo n) < R.function x} ∧
      {x | R.inputs.level b ≤ R.function x} ⊆ A ∧ InvUpTo (k+1) n A)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨univ, _, le_rfl, fun h => absurd h (lt_irrefl 0)⟩
    · obtain ⟨A, b, h1, h2⟩ := H _ _ n hn ((T.provenance.lo_lt n).trans (T.provenance.lt_hi n))
      exact ⟨A, b, h1, fun _ => h2⟩
  choose A b hb hA using H'
  exact ⟨ofSandwich T id strictMono_id (fun _ => rfl) A T.provenance.lo b (fun _ => le_rfl) hb
    (fun c => ⟨c, fun n hn => hn.trans (T.provenance.le_lo n)⟩) (fun n hn => (hA n hn).1)
    (fun n hn => Classical.choice (hA n hn).2.1) (fun n hn => (hA n hn).2.2.1)
    (fun n hn => (hA n hn).2.2.2.1), fun n hn => (hA n hn).2.2.2.2⟩

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem invUpTo_mono {j k n : ℕ} {A : Set (W U)} (hjk : j ≤ k) (h : InvUpTo k n A) : InvUpTo j n A :=
  ⟨fun h1 => h.1 (by omega), fun h2 => h.2.1 (by omega), fun h3 => h.2.2.1 (by omega),
   fun h4 => h.2.2.2.1 (by omega), fun h5 => h.2.2.2.2 (by omega)⟩

/-- Q1, NOT TOO STRONG: every leaf `improveTarget R k` (k ≤ 4) FOLLOWS from the frozen
target `H1Target R`. So the leaves are true whenever H1 is; no unusual stage `T`
can make a leaf false. -/
theorem improveTarget_of_h1Target (R : OriginalRealization U) (h : H1Target R) (k : ℕ)
    (hk : k ≤ 4) : improveTarget R k := by
  obtain ⟨O⟩ := h
  apply improveTarget_of_stageFree
  intro lo hi n hn _
  have hm : 0 < n + 2 * lo := by omega
  have hlo : lo ≤ O.provenance.lo (n + 2 * lo) := by
    have := O.provenance.le_lo (n + 2 * lo); omega
  refine ⟨O.ends.raw.tail (n + 2 * lo), max hi (O.provenance.hi (n + 2 * lo)), le_max_left _ _,
    O.ends.raw.closed _, ⟨O.neat _ hm⟩, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · exact lt_of_le_of_lt ((level_strictMono R).monotone hlo) (O.provenance.above hm hx)
  · exact O.provenance.deep hm (le_trans ((level_strictMono R).monotone (le_max_right _ _)) hx)
  · exact invUpTo_mono (by omega)
      ((O.toStage_cumulative _ hm).congr_parity (by omega))

#print axioms improveTarget_of_h1Target
#print axioms bottom_mem_frontier
#print axioms top_mem_frontier
#print axioms outside_iff
#print axioms improveTarget_of_stageFree
end Poincare4D.H1.RevH1
