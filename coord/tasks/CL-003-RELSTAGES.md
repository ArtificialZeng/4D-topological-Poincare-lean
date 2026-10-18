# CL-003-RELSTAGES — Relative standard Whitehead stages (Lemma 8.1's shrinking for standard inclusions)

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-RELUNCLASP**, **CL-003-STDSTAGES** (MERGED), **CL-003-STAGEWISE** (submitted), and their dependencies. D8 lane: the design-facing relative criterion.
- Dependencies: `CL-003-RELUNCLASP` (`exists_unclasp_rel`, `dPlane`, `z₀`), `CL-003-STDSTAGES` (`OpenPartialHomeomorph.exists_transport'`, `solidTorus_mono`), `CL-003-BOXCHART` (`exists_homeomorph_of_pairwise_disjoint_supports`), `CL-003-UNCLASP` (`whiteheadTube`, `whiteheadTube_subset_solidTorus`), `CL-003-RELNULL-2` (`ShrinksInside`), `CL-003-TWISTS` (`isConnected_solidTorus`, `isCompact_solidTorus`). Mathlib: `Filter.Tendsto.eventually`, `antitone_nat_of_succ_le`, `connectedComponentIn` API.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-RELSTAGES/`, `coord/tasks/CL-003-RELSTAGES.md` (+ `coord/handoffs/CL-003-RELSTAGES-*.md`, outside the candidate diff).
- Source: Freedman 1982, Lemma 8.1 (p. 427) with Diagram 8.2 (p. 428), through the Addendum to Theorem 7.1 (relative BSC): "`α_{1/3}` is approximable by homeomorphisms of pairs, which agree with `α_{1/3}` on `d` and near `∂d`", given shrinking homeomorphisms "the identity on `d` and near boundary `d`".

## Exact Lean content (namespace `Poincare4D.BingShrinking`, file `RelStandardStages.lean`)

```lean
theorem Whitehead.whiteheadTube_mono (h : r ≤ r') : whiteheadTube r ⊆ whiteheadTube r'

theorem shrinksInside_rel_of_standardWhiteheadStages {X : Type*} [MetricSpace X] {T : ℕ → Set X} {A : Set X}
    (hnest : ∀ k, T (k + 1) ⊆ T k) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {n : ℕ → ℕ} (φ : ∀ k, Fin (n k) → OpenPartialHomeomorph Ambient X)
    (hsrc : ∀ k m, solidTorus 2 ⊆ (φ k m).source)
    (hsub : ∀ k m, φ k m '' solidTorus 2 ⊆ T k)
    (hdisj : ∀ k, Pairwise fun m m' => Disjoint (φ k m '' solidTorus 2) (φ k m' '' solidTorus 2))
    (hA : ∀ k m, A ∩ φ k m '' solidTorus 2 ⊆ φ k m '' (dPlane ∩ solidTorus 2))
    (hcomp : ∀ k, ∀ x ∈ T (k + 1), ∃ m, connectedComponentIn (T (k + 1)) x ⊆ φ k m '' whiteheadTube (r k))
    (hequi : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ k m, φ k m '' ball z₀ s ⊆ ball (φ k m z₀) ε) :
    ShrinksInside T A
```

## Faithfulness notes

- Stages: nested, each `T k` containing finitely many pairwise disjoint charted copies of `solidTorus 2`; inside each charted torus the fixed set `A` is contained in the charted transverse plane `dPlane` (Diagram 8.2: `d` meets the stage at the point `z`), and the components of `T (k+1)` are charted standard clasped tubes of radius `r k`, with `r k → 0` (the tubes thin out — this is why the stage can be made small *relative to `d`*: a component meeting `d` in a disk of radius `r` cannot be made smaller than `2r` while `d` is fixed; see `Stagewise`).
- The move for `(i, ε)`: pick `s` from the equicontinuity of the charts at `z₀`, the relative unclasping `g` and radius `r₀` for `s` (`exists_unclasp_rel`), and a stage `k ≥ i` with `r k ≤ min r₀ (1/2)`; transport `g` along each chart of stage `k` (`exists_transport'`, support `solidTorus 2`), combine over the disjoint charted tori. The combined homeomorphism fixes `A` (inside a charted torus `A` lies in the charted plane, which `g` fixes pointwise; outside all tori nothing moves), is the identity outside `T i`, respects the components of `T i` (the charted tori are connected and invariant), and carries each component of `T (k+1)` — a subset of a charted tube of radius `≤ r₀` — into the chart image of the model ball of radius `s` about `z₀`, hence into a ball of radius `ε/2` of `X`.
- `hequi` (equicontinuity of all charts at `z₀`) is the metric control missing from a purely topological chart hypothesis; it holds when the design's charts at all stages are restrictions of finitely many maps composed with contractions (e.g. a self-similar sequence). Without it, "small in the model" does not transfer to "small in `X`".
- Not claimed: the §6 design's data; a disk version with "identity near `∂d`" (implied, since the whole plane is fixed).

## Nonvacuity and consumers

- `T k = ∅`, `n k = 0`, any `r`, `A = ∅`. Consumer: Step 2 of §8 — `α₁` ABH rel `d_i` feeds `NearHomeomorphismRel.image_flatTwoCell` (CL-003-FLATPERSIST) and Theorem 7.2 (CL-003-RELSTAR-3); the design (D6/D8) must supply the charts with the plane and the thinning radii.

## Completion criteria

`tools/lean_check.py --task CL-003-RELSTAGES` over the import closure; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
