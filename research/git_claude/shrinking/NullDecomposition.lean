import Theorem81Assembly

/-!
# The decomposition relation of a null family (first step of the second quotient, proposal `bca09740`)

For a family `E : ι → Set X` of subsets of a metric space, `nullRel E x y` means that `x = y` or that `x` and `y` lie
in a common member.

* `isClosed_nullRel`: if the members are closed and the family is null (`NullFamily`, Theorem81Assembly.lean), the
  relation is closed in `X × X`. This is the upper semicontinuity of the decomposition. Proof by sequences: a limit
  pair at distance `δ > 0` is eventually approached by pairs in members of diameter at least `δ / 2`. Nullity leaves
  finitely many such members, so by pigeonhole one member contains infinitely many of the pairs, and it is closed.
* `nullSetoid`: for pairwise disjoint members, the relation is an equivalence relation.

This is generic and is the input of the quotient-topology route to the second quotient `α₂` (Hausdorff, second
countable, metrizable). It is not DS-041's nullity transport. Not claimed: the quotient itself, its metrization,
the fibre law of `α₂`, Theorem 8.1.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Filter

variable {X : Type*} [MetricSpace X] {ι : Type*}

/-- The decomposition relation of a family of sets: equal, or in a common member. -/
def nullRel (E : ι → Set X) (x y : X) : Prop := x = y ∨ ∃ i, x ∈ E i ∧ y ∈ E i

/-- **Upper semicontinuity: the decomposition relation of a null family of closed sets is closed.** -/
theorem isClosed_nullRel {E : ι → Set X} (hc : ∀ i, IsClosed (E i)) (hnull : NullFamily E) :
    IsClosed {p : X × X | nullRel E p.1 p.2} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  show p.1 = p.2 ∨ ∃ i, p.1 ∈ E i ∧ p.2 ∈ E i
  by_cases hxy : p.1 = p.2
  · exact Or.inl hxy
  right
  have hδ : 0 < dist p.1 p.2 := dist_pos.2 hxy
  have hev : ∀ᶠ n in atTop, dist p.1 p.2 / 2 < dist (u n).1 (u n).2 := by
    have h1 : Tendsto (fun n => dist (u n).1 (u n).2) atTop (𝓝 (dist p.1 p.2)) :=
      ((continuous_fst.dist continuous_snd).tendsto p).comp hlim
    exact h1.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set F : Set ι := {i | ∃ x ∈ E i, ∃ x' ∈ E i, dist p.1 p.2 / 2 ≤ dist x x'} with hF
  have hmem : ∀ n ≥ N, ∃ i, (u n).1 ∈ E i ∧ (u n).2 ∈ E i ∧ i ∈ F := by
    intro n hn
    have hd := hN n hn
    rcases hu n with h | ⟨i, h1, h2⟩
    · rw [h, dist_self] at hd
      linarith
    · exact ⟨i, h1, h2, _, h1, _, h2, hd.le⟩
  have : Nonempty ι := ⟨(hmem N le_rfl).choose⟩
  choose! idx hidx1 hidx2 hidx3 using hmem
  have hfin : F.Finite := hnull (dist p.1 p.2 / 2) (by positivity)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ F, ∃ᶠ n in atTop, idx n = i := by
    by_contra hcon
    simp only [not_exists, not_and, Filter.not_frequently] at hcon
    have h1 : ∀ᶠ n in atTop, ∀ i ∈ F, idx n ≠ i := (Filter.eventually_all_finite hfin).2 hcon
    have h2 : ∀ᶠ n in atTop, idx n ∈ F := eventually_atTop.2 ⟨N, fun n hn => hidx3 n hn⟩
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact hn1 _ hn2 rfl
  have hfreq : ∃ᶠ n in atTop, idx n = i ∧ N ≤ n := hi.and_eventually (eventually_ge_atTop N)
  refine ⟨i, (hc i).mem_of_frequently_of_tendsto ?_ ((continuous_fst.tendsto p).comp hlim),
    (hc i).mem_of_frequently_of_tendsto ?_ ((continuous_snd.tendsto p).comp hlim)⟩
  · exact hfreq.mono fun n ⟨h1, h2⟩ => h1 ▸ hidx1 n h2
  · exact hfreq.mono fun n ⟨h1, h2⟩ => h1 ▸ hidx2 n h2

/-- For pairwise disjoint members, the decomposition relation is an equivalence relation. -/
def nullSetoid (E : ι → Set X) (hd : Pairwise fun i j => Disjoint (E i) (E j)) : Setoid X where
  r := nullRel E
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | ⟨i, hx, hy⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, hy, hx⟩
    · rintro x y z (rfl | ⟨i, hx, hy⟩) (rfl | ⟨j, hy', hz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hy', hz⟩
      · exact Or.inr ⟨i, hx, hy⟩
      · by_cases hij : i = j
        · subst hij
          exact Or.inr ⟨i, hx, hz⟩
        · exact absurd hy' (Set.disjoint_left.1 (hd hij) hy)

end Poincare4D.BingShrinking

#print axioms Poincare4D.BingShrinking.isClosed_nullRel
