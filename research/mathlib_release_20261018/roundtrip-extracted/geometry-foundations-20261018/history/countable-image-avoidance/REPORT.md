# Independent review: CountableImageAvoidance

**FINAL PASS (official 4.35)**. All 49 source lines, both public proofs and the exact native Hausdorff-dimension statements used by them were read. The source was not changed.

- Source: [CountableImageAvoidance.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations/CountableImageAvoidance.lean)
- Frozen source SHA256: `a6c3dc12a26e459c9b00dd4e8663cf9e2990b16622966d4192839168c22476f2`
- Reviewer: `cell_stretching`, independent of author `geometry_replacement`.
- Reproduce: `python3 research/mathlib_foundations_peer_review_countable_image/verify.py`
- Evidence: [verification.json](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations_peer_review_countable_image/evidence/verification.json), [all-public audit](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations_peer_review_countable_image/evidence/AxiomAudit.lean), [before](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations_peer_review_countable_image/evidence/source-hashes-before.json), [after](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations_peer_review_countable_image/evidence/source-hashes-after.json).

## Exact scope and proof

The first theorem (29–35) concerns a countable family of **globally differentiable** maps from the same finite-dimensional real normed source `E` into `F`, with the strict inequality `finrank ℝ E < finrank ℝ F`. It proves density of the complement of the union of their full ranges. This is the actual countable-union Hausdorff-dimension argument: native `Differentiable.dimH_range_le` bounds each range by the common source dimension; native `dimH_iUnion` turns the countable union's dimension into the supremum; the supremum has the same strict bound; native `dense_compl_of_dimH_lt_finrank` gives density.

This is **not** the invalid inference that complements of countably many arbitrary sets are dense merely because each complement is dense. The real dimension bound controls their union. Native inputs inspected in the pinned Mathlib source are `Topology/MetricSpace/HausdorffDimension.lean:189` (`dimH_iUnion`), `:526` (dense complement from dimension), `:590` (differentiable range dimension). The existing single-map corollary at `:606` also confirms that this new statement is a useful countable-family packaging of existing results, not a new Sard theorem.

Although no `FiniteDimensional ℝ F` instance appears explicitly in the source, the finrank inequality forces the target finrank positive, hence finite-dimensionality; the native dense-complement lemma derives that instance. The statement must not be described as providing the same strict-finrank theorem for a genuinely infinite-dimensional target (whose finrank is 0). The maps need no C¹, properness, injectivity or immersion assumption. Their source is common across the countable family; varying-dimension charts would need actual reparametrization/extension rather than an unproved application of this interface.

The second theorem (39–49) really selects a point in **any** positive-radius ball about **any** center, outside every whole range. Its `‖v-c‖<r` matches `dist(v,c)` and its returned `∀i x, f i x≠v` has the correct equality orientation. It simply applies the proven density to that nonempty open ball; no desired parameter is assumed as input. It makes no compact localization, derivative-error, preservation-of-protected-region, or triple-free-final-map claim; those are downstream consumer obligations.

## Independent verification

- Fresh complete source → own object: exit 0, empty diagnostics; both public queries: exit 0, only standard three axioms.
- Actual recursive import headers including implicit Init: **4319**. Distinct tracked source/config/checker/snapshot/audit hashes: **4352**, all unchanged.
- Strict Mathlib/package/toolchain-only `LEAN_PATH`; the whole author research directory and author objects are excluded. Normal external Mathlib/package caches are reused rather than globally rebuilt.
- Forbidden tokens, special options, unresolved imports and warnings: zero. Every source hash agrees with the pinned author source SHA.
- The author aggregate manifest was then still completing 4.36 cache work. The peer records its immutable source/query snapshot separately so that a version-status update cannot masquerade as a proof-source change. **This independent review ran 4.35 only** and makes no independent 4.36 claim.

No mathematical blocker or repair recommendation was found. No novelty or guaranteed upstream acceptance is claimed.
