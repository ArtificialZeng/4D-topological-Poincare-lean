# CompactTripleAvoidance: final author record

Both official-version fresh checks passed. The frozen source has **2 public declarations**, no special options, no project/reference imports and no additional axioms. This is a small combination of existing Mathlib compact-neighborhood and normed-group results, not a claimed new mathematical discovery.

- Source: [CompactTripleAvoidance.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations/CompactTripleAvoidance.lean)
- SHA256: `5c8fc63483a7e6870977b3af7785a2f82582dbb624f10070bd4ab5105b0f95ba`
- Freeze: [CompactTripleAvoidance-freeze.json](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations/CompactTripleAvoidance-freeze.json)
- Reproduce: `python3 research/mathlib_foundations/verify_compact_triple_avoidance.py`

## Exact interfaces

`IsCompact.exists_pos_forall_ne_zero_of_norm_sub_lt` (source 27): for an arbitrary topological `X`, normed additive commutative group `F`, compact `s:Set X`, and `f:X→F` continuous on `s` with no zeros there, returns a positive ε such that any `g` with `‖g x-f x‖<ε` on `s` also has no zeros there. No continuity of `g` is required.

`IsCompact.exists_pos_forall_not_coincidence_triple_of_norm_sub_lt` (source 48): `E,G` are arbitrary topological spaces, `F` is only a normed additive commutative group, `T:Set ((E×E)×G)` is compact, and `δ:E→F`, `f:G→F` are continuous. If every `p∈T` avoids `δ p.1.1=f p.2 ∧ δ p.1.2=f p.2`, it returns one positive ε controlling **both** first-source value errors. For any same perturbed map `g:E→F` satisfying those two bounds, the triple is still excluded everywhere on the same `T`.

The two bounds use only values at the two projections of `T`; no global error, source norm, derivative, immersion, finite-dimensionality, or regularity of `g` is assumed. Degenerate/empty `T` and coincident first sources are handled by the statement itself. There is no conclusion outside `T`.

## Proof and actual induction use

The first proof takes the actual compact image `f''s`, contained in the open complement of zero, and uses native `IsCompact.exists_cthickening_subset_open`. The second takes the actual difference pair `(δz-fu,δw-fu)`, whose zero is exactly the excluded conjunction. For the perturbed pair, subtraction cancels the fixed map `f`; the product norm is the maximum of the two component errors. The positive ε from the first theorem therefore applies directly, without a loss factor or an uncalibrated norm identification.

For the intended finite compact pair-region induction, use this bound together with the regular-coincidence and self-position bounds (take their positive minimum). This theorem preserves an **already excluded** mixed triple condition on a compact region while arranging another region. It does not independently construct the first triple-free map, capture new coincidences outside the chosen compact domain, or prove the protected-boundary cases. Those remain actual hypotheses/obligations of the simultaneous consumer rather than hidden output of this lemma.

## Fresh verification

| Official toolchain | Full source | Public axiom queries | Actual header sources | Tracked hashes |
|---|---|---|---|---|
| 4.35.0 | exit 0, empty diagnostics | 2/2 standard three | 3327 | 3357, unchanged |
| 4.36.0-rc1 | exit 0, empty diagnostics | 2/2 standard three | 3398 | 3428, unchanged |

The only transitive logical axioms are `propext`, `Classical.choice`, `Quot.sound`. All actual import headers (including implicit Init), package configurations, normalized environment, checker and query source were hashed before and after. Both author runs exclude the author research directory from `LEAN_PATH` and freshly create the reviewed object's output; only normal toolchain/Mathlib/package caches are reused. Unresolved imports, forbidden tokens and warnings are all zero.

Evidence: [4.35 verification](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations/triple-avoidance-435/verification.json), [4.36 verification](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations/triple-avoidance-436/verification.json). Full commands and environment are recorded there/in the neighboring evidence files. Initial development failed only because the minimal import list omitted native `Normed.Group.Uniform`'s topological-add-group instance; the final source explicitly imports it and both frozen-version runs pass. No frozen existing Lean, canonical, reference or project configuration was changed. Independent review is not claimed by this author record.
