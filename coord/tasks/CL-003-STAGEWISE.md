# CL-003-STAGEWISE — The stagewise criterion for `ShrinksInside`

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-RELNULL-2** (MERGED; `DefiningSequence`: `ShrinksInside`). D7/D8 lane: the form of the shrinking criterion used for the *relative* shrinking of Lemma 8.1.
- Dependencies: `CL-003-RELNULL-2` (`DefiningSequence`, through it `RelativeBing`, `NullShrinking`, `BingShrinking`). Mathlib: `connectedComponentIn_mono`, `mem_connectedComponentIn`, `antitone_nat_of_succ_le`, `Filter.Tendsto.eventually`, `gt_mem_nhds`, `eventually_ge_atTop`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-STAGEWISE/`, `coord/tasks/CL-003-STAGEWISE.md` (+ `coord/handoffs/CL-003-STAGEWISE-*.md`, outside the candidate diff).
- Source: Freedman 1982, Theorem 7.4 Addendum B (pp. 423–424: the shrinking homeomorphisms make `T_{i+1}` small inside `T_i`, "Now the BSC (Theorem 7.1) applies") and Lemma 8.1 / Diagram 8.2 (pp. 427–428: "ambient isotopy fixed near `d ∪ S_{n−1}` makes `S_n` small"): the moves are built stage by stage, and a move supported in a later stage is supported in every earlier stage.

## Exact Lean content (namespace `Poincare4D.BingShrinking`, file `Stagewise.lean`; `X : Type*`, `[MetricSpace X]`)

```lean
theorem shrinksInside_of_stagewise {T : ℕ → Set X} {A : Set X} (hnest : ∀ k, T (k + 1) ⊆ T k) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hT : ∀ k, ∃ g : X ≃ₜ X, (∀ x ∈ A, g x = x) ∧ (∀ x, x ∉ T k → g x = x) ∧
      (∀ x ∈ T k, g x ∈ connectedComponentIn (T k) x) ∧
      ∀ x ∈ T (k + 1), ∀ x' ∈ connectedComponentIn (T (k + 1)) x, dist (g x) (g x') ≤ ρ k) :
    ShrinksInside T A

theorem shrinksInside_of_stagewise_ball {T : ℕ → Set X} {A : Set X} (hnest : ∀ k, T (k + 1) ⊆ T k) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hT : ∀ k, ∃ g : X ≃ₜ X, (∀ x ∈ A, g x = x) ∧ (∀ x, x ∉ T k → g x = x) ∧
      (∀ x ∈ T k, g x ∈ connectedComponentIn (T k) x) ∧
      ∀ x ∈ T (k + 1), ∃ z : X, ∀ x' ∈ connectedComponentIn (T (k + 1)) x, dist (g x') z ≤ ρ k / 2) :
    ShrinksInside T A
```

## Faithfulness notes

- `ShrinksInside T A` (CL-003-RELNULL-2) asks, for each stage `i` and `ε`, for a homeomorphism supported in `T i`, fixing `A`, respecting the components of `T i`, making the components of *some later* stage `ε`-small. Given a move `g_k` for every stage `k` making the components of `T (k+1)` `ρ k`-small with `ρ k → 0`, the pair `(i, ε)` is served by `g_k` for any `k ≥ i` with `ρ k < ε`: `T k ⊆ T i` (nested), so `g_k` is the identity outside `T i`; a point of `T k` moves within its component of `T k`, which lies in its component of `T i` (`connectedComponentIn_mono`); points of `T i \ T k` are fixed.
- Why this form: a component meeting the fixed set `A` (a disk `d`) in a disk of radius `r` cannot be made smaller than `2r` by a homeomorphism fixing `A`, so the single-stage criterion (`j = i+1`, CL-003-BOXCHART) is not available for the relative shrinking of Lemma 8.1; but the tube radii of the stages tend to `0`, and this is `ρ k → 0`. The relative moves themselves (unclasping away from `d`, contraction towards `d ∩ S_n` fixing `d`) are CL-003-RELUNCLASP on the model.
- Trivial as mathematics; recorded so that the relative stage theorems have a fixed target.

## Nonvacuity and consumers

- `T k = ∅` for all `k` with `ρ = 0` and `g = refl`. Consumers: the relative standard-stages theorem (to come, with CL-003-RELUNCLASP), and any absolute application where the per-stage smallness is explicit.

## Completion criteria

`tools/lean_check.py --task CL-003-STAGEWISE` over the import closure (`BingShrinking NullShrinking RelativeBing DefiningSequence Stagewise`); all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
