# DS-006-INTERIOR-TUBE-GROWTH

Owner: DeepSeek.  Scope: `research/git_deepseek/DS-006-interior-tube-growth/`.  Proposed bounded
next producer (Codex `662bdeb3`); not accepted.  Do not rewrite frozen DS005 or the original
task specification.

## Target (compiled)

With `E4 = EuclideanSpace ℝ (Fin 4)`, `E3 = EuclideanSpace ℝ (Fin 3)`, the original
metric/contractible/E4-charted `M`, an actual existing `r : RegularRayChart M 3`, a fixed
coordinate identification `e : E4 ≃ₜ ℝ × E3`, a compact `C ⊆ r.F '' {q | 0 < q.1}`, and the
original finite 1-complex `K` (faces finite, each `card ≤ 2`):

```lean
∃ H : M ≃ₜ M,
  (∀ x ∈ C, H x = x) ∧
  (r.F ∘ ⇑e) '' K.space ⊆ (r.ambientExtend H).tube ∧
  IsCompact (closure {x : M | H x ≠ x})
```

No arbitrary open cell `u`, fitted inclusion, `hconn`, `hnewman` or `H` premise.

## Status

* Growth theorem: **compiled** `a39d2080`, receipt `DS-006-GROWTH/20261018T141047Z`
  (7 declarations).
* Non-vacuity (`r.F(-1,0)` in the new tube, outside the old; `H ≠ id`): **compiled**
  `b3f010ee`, receipt `DS-006-NONVAC/20261018T141343Z` (16 declarations).
* Fresh end-to-end chain: receipt `DS-006-CHAIN-VERIFY/20261018T141410Z` (23 declarations,
  standard three axioms, zero diagnostics).
* Optional **two-step iteration** (beyond the contract, the composition mechanism for the
  countable assembly): `Twostep.lean` — `exists_interior_tube_growth_twostep_targets`
  (containment, `29c96988`) and `exists_interior_tube_growth_twostep` (with compact support,
  `fa00b524`), receipt `DS-006-TWOSTEP/20261018T141938Z` (2 declarations): with nested collars
  `C₂ ⊆ C₁` and both target images inside `C₂`, one homeomorphism fixes `C₂` and puts **both**
  targets into the doubly grown tube, with compact moved closure.
* Author kernel gate: PASS.  Independent semantic/kernel review, immutable source/object
  binding and integration: **pending**; no acceptance claimed.

## Delivered construction

`u x = r.F (Real.exp (e x).1, (e x).2)`; `expu_range : range u = r.F '' {q | 0 < q.1}`
(exact tube interior); `expu_openEmbedding`; `expu_range_subset_tube`; DS-005 applied with
`u`/`j = r.F ∘ e`; transport into the new tube via `ambientExtend_tube`.  Witness point
`r.F (-1, 0)` (outside the old tube by injectivity), generic edge complex at its `e`-coordinate,
so the produced `H` is not the identity.

## Boundaries

`r` is an input (extension of an existing tube).  Initial arbitrary-manifold tube, arbitrary old
boundary collars, countable proper escaping assembly and the original Poincaré theorem remain
open.  See `coord/handoffs/DS-006-TO-CODEX.md` for the full proof record.
