import DefiningSequence

/-!
# The stagewise criterion for `ShrinksInside`

`ShrinksInside T A` (`DefiningSequence`) asks, for every stage `i` and `ε`, for a homeomorphism supported in `T i`,
fixing `A`, respecting the components of `T i`, which makes the components of *some later* stage `T j` `ε`-small.
Freedman's shrinking homeomorphisms (Theorem 7.4, Addendum B; Lemma 8.1, Diagram 8.2) are built stage by stage:
the move at stage `k` makes the components of `T (k+1)` small inside `T k`. Since a move supported in `T k ⊆ T i`
is in particular supported in `T i`, it suffices to have, for every stage `k`, a move making the components of
`T (k+1)` `ρ k`-small with `ρ k → 0`: for the pair `(i, ε)` take the move of a stage `k ≥ i` with `ρ k < ε`.

This is the form needed for the *relative* criterion (fixed set `A` = a disk `d`): a component meeting `d` in a
disk of radius `r` cannot be made smaller than `2r` by a homeomorphism fixing `d`, so single-stage smallness is
bounded below by the tube radius; but the tube radii of the stages tend to `0`, which is exactly `ρ k → 0`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Filter

variable {X : Type*} [MetricSpace X]

/-- **Stagewise criterion.** If the stages are nested and every stage `k` has a move `g` (identity on `A` and
outside `T k`, moving points of `T k` within their components) making every component of `T (k+1)` `ρ k`-small,
with `ρ k → 0`, then `ShrinksInside T A`. -/
theorem shrinksInside_of_stagewise {T : ℕ → Set X} {A : Set X} (hnest : ∀ k, T (k + 1) ⊆ T k) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hT : ∀ k, ∃ g : X ≃ₜ X, (∀ x ∈ A, g x = x) ∧ (∀ x, x ∉ T k → g x = x) ∧
      (∀ x ∈ T k, g x ∈ connectedComponentIn (T k) x) ∧
      ∀ x ∈ T (k + 1), ∀ x' ∈ connectedComponentIn (T (k + 1)) x, dist (g x) (g x') ≤ ρ k) :
    ShrinksInside T A := by
  intro i ε hε
  obtain ⟨k, hki, hk⟩ : ∃ k, i ≤ k ∧ ρ k < ε := by
    obtain ⟨k, hk1, hk2⟩ := ((hρ.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop i)).exists
    exact ⟨k, hk2, hk1⟩
  obtain ⟨g, hgA, hgT, hgcomp, hsmall⟩ := hT k
  have hTk : T k ⊆ T i := antitone_nat_of_succ_le hnest hki
  refine ⟨k + 1, g, hgA, fun x hx => hgT x fun hx' => hx (hTk hx'), fun x hx => ?_,
    fun x hx x' hx' => (hsmall x hx x' hx').trans_lt hk⟩
  by_cases hxk : x ∈ T k
  · exact connectedComponentIn_mono x hTk (hgcomp x hxk)
  · rw [hgT x hxk]
    exact mem_connectedComponentIn hx

/-- Smallness via a centre: if every component of `T (k+1)` is carried into a closed ball of radius `ρ k / 2`. -/
theorem shrinksInside_of_stagewise_ball {T : ℕ → Set X} {A : Set X} (hnest : ∀ k, T (k + 1) ⊆ T k) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hT : ∀ k, ∃ g : X ≃ₜ X, (∀ x ∈ A, g x = x) ∧ (∀ x, x ∉ T k → g x = x) ∧
      (∀ x ∈ T k, g x ∈ connectedComponentIn (T k) x) ∧
      ∀ x ∈ T (k + 1), ∃ z : X, ∀ x' ∈ connectedComponentIn (T (k + 1)) x, dist (g x') z ≤ ρ k / 2) :
    ShrinksInside T A := by
  refine shrinksInside_of_stagewise hnest hρ fun k => ?_
  obtain ⟨g, hgA, hgT, hgcomp, hball⟩ := hT k
  refine ⟨g, hgA, hgT, hgcomp, fun x hx x' hx' => ?_⟩
  obtain ⟨z, hz⟩ := hball x hx
  calc dist (g x) (g x') ≤ dist (g x) z + dist (g x') z := dist_triangle_right _ _ _
    _ ≤ ρ k / 2 + ρ k / 2 := add_le_add (hz x (mem_connectedComponentIn hx)) (hz x' hx')
    _ = ρ k := by ring

end Poincare4D.BingShrinking

end
