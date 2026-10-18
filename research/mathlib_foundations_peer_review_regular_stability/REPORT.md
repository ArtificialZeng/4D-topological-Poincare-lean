# Independent review: CompactRegularStability

**FINAL PASS** — full mathematical reading and independent official Lean 4.35.0 full-source compilation of the frozen file, followed by both public axiom queries. No author source, reference, canonical file or configuration was changed. No author research object directory was on the peer `LEAN_PATH`.

- Source: [CompactRegularStability.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations/CompactRegularStability.lean)
- Frozen SHA256: `56025743d4d1f4363ac34c9a656e83b012a42b3898c20139f3c1e3d20179e18a`
- Reviewer: `cell_stretching`, independent of author `geometry_replacement`.
- Reproduction: `python3 research/mathlib_foundations_peer_review_regular_stability/verify.py`
- Evidence: [verification.json](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations_peer_review_regular_stability/evidence/verification.json), [AxiomAudit.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations_peer_review_regular_stability/evidence/AxiomAudit.lean), [before hashes](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations_peer_review_regular_stability/evidence/source-hashes-before.json), [after hashes](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_foundations_peer_review_regular_stability/evidence/source-hashes-after.json).

## Mathematical contract

The source has exactly two explicit public declarations, no private helpers, no local special options, and only three Mathlib imports. All 78 lines were read. Both statements concern **injectivity at zeros in the same fixed compact parameter set**.

1. `IsCompact.exists_pos_forall_injective_at_zero_of_norm_sub_lt` (lines 29–62): `s` is compact in an arbitrary topological parameter space `X`; the linear source `E` is finite-dimensional over ℝ; the normed target `F` can be infinite-dimensional and incomplete. Original fields `f : X → F` and `A : X → E →L[ℝ] F` are continuous **on `s`**. `A x` need only be injective at the original zeros `f x=0`. A positive common ε guarantees that pointwise value and operator-norm errors both below ε on `s` imply `g x=0 → Injective (B x)` there. The perturbed `g` and `B` need not be continuous or derivative-related; this is an honest data-stability statement, not an unproved assertion of perturbed smoothness.

2. `IsCompact.exists_pos_forall_injective_fderiv_at_zero_of_norm_sub_lt` (lines 67–78): for an original globally `C¹` map, specialize `A` to `fderiv ℝ f` and `B` to `fderiv ℝ g`. Global `C¹` gives exactly the two original continuous fields used in the first theorem. The conclusion does not claim continuity/differentiability of `g`, local immersion away from its zeros, surjectivity in unequal dimensions, or finiteness of a fiber.

The argument uses the actual compact image `K={(f x,A x) | x∈s}` (40–41), which lies in the genuine open set `{value≠0} ∪ {linear map injective}` (42–51). Openness of injectivity is valid because **the linear source is finite-dimensional** (`Mathlib/Analysis/Normed/Module/FiniteDimension.lean:264`). The native compact closed-thickening lemma (`Mathlib/Topology/MetricSpace/Thickening.lean:426`) gives ε>0. Both perturbed norms control product distance via its max metric (55–58); hence every new zero lies on the injective branch of the open set (59–62). No circular regularity assumption is made about the perturbed fields. Empty compact sets and zero-dimensional linear sources are covered without new hypotheses.

## Actual Whitney consumer boundary

This lemma is suitable for preserving an already-established difference-map regularity condition on a compact pair set `K×L` while performing a C⁰/C¹-small self-position perturbation. In the equal four-dimensional coincidence-map application, injectivity can subsequently be converted to bijectivity using the ordinary finite-dimensional linear theorem; this conversion is not required or claimed for arbitrary targets here.

**It does not capture new intersections outside that compact pair set.** To remove a `second∈L` restriction, the actual consumer must separately use properness of the fixed surface and a common compact target neighborhood for all candidate perturbed disk images, then prove that every new coincidence has its second source in `L`. Nor does binary regularity by itself exclude mixed triple coincidences or supply the ordinary exit boundary lift. These obligations are recorded in [the simultaneous-filling consumer audit](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/simultaneous-filling-consumer-audit.md); they are not objections to this correctly scoped stability lemma.

## Independent checks

| Check | Result |
|---|---|
| Official compiler | `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` |
| Fresh whole-source → peer object | exit 0, empty diagnostic log |
| Both public `#print axioms` | exit 0; exactly `propext`, `Classical.choice`, `Quot.sound` |
| Actual recursive header sources, including implicit Init closure | 4096 |
| Distinct tracked source/config/manifest/checker/audit hashes | 4129 |
| Before/after hashes and frozen source | identical |
| Forbidden tokens / unresolved imports / warnings | 0 / 0 / 0 |

The independent environment contains only peer output, the pinned Mathlib/package normal caches and the official toolchain. The entire author `research/mathlib_foundations` directory is excluded. Cached external Mathlib dependencies are reused; the reviewed source and its object are fresh. This review independently ran **4.35 only**. Both author 4.35/4.36-rc1 JSON records were inspected as provenance; their 4.36 success is not represented as an independent 4.36 check.

No mathematical blocker or source repair recommendation was found. No novelty or upstream Mathlib acceptance is claimed.
