import IdealDiskHeightsTarget

/-!
# Ideal design P2: path designs (frozen target)

Specification `research/git_claude/ideal_path_design/SPEC.md` §2, §7. A path design gives every word `e` (a cell of
the Cantor construction) a finite set `P e` of paths, the tubes over that cell (Freedman 1982, pp. 398–402: the
tubes over different cells belong to different trees).

* `IsPathDesign P`: every `P e` is finite; every path over `e ++ [d]` extends a path over `e` by a nonempty path
  (ext); two different paths over one word first differ at two steps with the same valence and different ports
  (anti).
* `relBelow P e p w = {r | p ++ r ∈ P (e ++ w)}`: the paths below the tube `p` over the sub-cells of `e`.
* `uniformDesign n₀ s₀ m`: all paths of `m (|e| + 1)` steps with valence `n₀` and sign bit `s₀`.

**`idealPathDesignTarget`.**
1. For every path design:
   - the tubes over one word are pairwise disjoint;
   - two comparable paths over one word are equal;
   - every path over `e ++ w` has an ancestor over `e`: it is `p ++ r` with `p ∈ P e`, `r ≠ []` when `w ≠ []`, and
     `p` is the only prefix of it in `P e`;
   - for `w ≠ []` its tube lies in the OPEN tube of the ancestor;
   - `relBelow P e p` is a relative design (`IsRelDesign`, the hypothesis of `idealDiskHeightsTarget`) for every
     `p ∈ P e`.
2. Non-vacuity: `uniformDesign n₀ s₀ m` is a path design for `0 < m`, and every `uniformDesign n₀ s₀ m e` is
   nonempty for `0 < n₀`.

Not claimed: heights, disks, the four-dimensional design, shrinking, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric
open Poincare4D.BingShrinking.Whitehead (stageT)

/-- A path design: for every word a finite set of paths, with (ext) and (anti). -/
structure IsPathDesign (P : List Bool → Set (List Step)) : Prop where
  finite : ∀ e : List Bool, (P e).Finite
  ext : ∀ (e : List Bool) (d : Bool), ∀ p ∈ P (e ++ [d]), ∃ q ∈ P e, ∃ r : List Step, r ≠ [] ∧ p = q ++ r
  anti : ∀ e : List Bool, ∀ p ∈ P e, ∀ p' ∈ P e, p ≠ p' →
    ∃ (q : List Step) (st st' : Step) (t t' : List Step),
      p = q ++ st :: t ∧ p' = q ++ st' :: t' ∧ st.n = st'.n ∧ (st.k : ℕ) ≠ (st'.k : ℕ)

/-- The relative design below the tube `p` over the word `e`. -/
def relBelow (P : List Bool → Set (List Step)) (e : List Bool) (p : List Step) : List Bool → Set (List Step) :=
  fun w => {r | p ++ r ∈ P (e ++ w)}

/-- All paths of `m (|e| + 1)` steps with valence `n₀` and sign bit `s₀`. -/
def uniformDesign (n₀ : ℕ) (s₀ : Bool) (m : ℕ) : List Bool → Set (List Step) :=
  fun e => {l | l.length = m * (e.length + 1) ∧ ∀ st ∈ l, st.n = n₀ ∧ st.s = s₀}

/-- **Path designs.** -/
def idealPathDesignTarget : Prop :=
  (∀ P : List Bool → Set (List Step), IsPathDesign P →
    (∀ e : List Bool, ∀ p ∈ P e, ∀ p' ∈ P e, p ≠ p' →
      Disjoint (pathMap p '' stageT) (pathMap p' '' stageT)) ∧
    (∀ e : List Bool, ∀ p ∈ P e, ∀ p' ∈ P e, p <+: p' → p = p') ∧
    (∀ (e w : List Bool), ∀ p' ∈ P (e ++ w), ∃ p ∈ P e, ∃ r : List Step, p' = p ++ r ∧ (w ≠ [] → r ≠ []) ∧
      ∀ q ∈ P e, q <+: p' → q = p) ∧
    (∀ (e w : List Bool), w ≠ [] → ∀ p' ∈ P (e ++ w), ∃ p ∈ P e,
      pathMap p' '' stageT ⊆ pathMap p '' (univ ×ˢ ball (0 : ℂ) 2)) ∧
    (∀ e : List Bool, ∀ p ∈ P e, IsRelDesign (relBelow P e p))) ∧
  (∀ (n₀ : ℕ) (s₀ : Bool) (m : ℕ), 0 < m → IsPathDesign (uniformDesign n₀ s₀ m)) ∧
  (∀ (n₀ : ℕ) (s₀ : Bool) (m : ℕ), 0 < n₀ → ∀ e : List Bool, (uniformDesign n₀ s₀ m e).Nonempty)

end Poincare4D.IdealDesign
