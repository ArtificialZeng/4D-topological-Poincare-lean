# Bounded higher-handle consumer map

This inspected only the existing index-two/three geometry, restriction
fibrations, source charts, compact-convex comparison, GeneralComparison,
Mathlib's model-category instances/Brown lemma and stereographic sphere file.
It is not a whole-repository absence claim.

## Literal existing types and sets

- `LashofTwoHandleGeometry.Space = EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`.
  `core = {x | ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1}`;
  `attaching = {x | ‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1}`.
- `LashofThreeHandleGeometry.Space = EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)`.
  The core/attaching formulas are identical with the actual side/free factors.
- `Targets.lean` defines each negative/positive half by the extra original
  coordinate inequality `x.1 0 ≤ 0` / `0 ≤ x.1 0`, and each equator by `x.1 0 = 0`.
  It type-checks the actual equator-to-half regular restriction targets.
  This file records definitions and checked API signatures only, not completed
  half/overlap comparisons or fibration proofs.

The literal sources have ordinary product norms. Existing actual differential
comparison is for an inner-product model E and target E. One cannot instantiate
it by pretending the ordinary max-norm product is the l2 Euclidean model.
Either exact source/model transport to Euclidean4 must be exhibited, or the
point-comparison generality must be extended honestly. Source-only transport
keeps Q fixed and therefore cannot silently change target Space to Euclidean4.

## What is directly reusable

| Input | Actual existing theorem | Boundary |
| --- | --- | --- |
| Original whole core → attaching regular fibration | `LashofRegularGermSSet.index_two_restriction_fibration`, `index_three_restriction_fibration` | Does NOT state hemisphere → equator fibration |
| Formal restriction | `LashofFormalGermSSet.formal_restriction_fibration hsubset hclosed` | K arbitrary, source metrizable, exact original formal sets |
| Closed overlap descent of objects/maps | `LashofRegularClosedSSet.restriction_isPullback`, formal analogue | Strict pullback, not yet homotopy-equivalence descent |
| Actual compact convex carrier comparison | `LashofActualCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence` | Exact original K and center, finite-dimensional inner-product E, dimension4, target E |
| Actual source pair transport | `LashofRegularSourceChart.chartIso`, `LashofFormalSourceChart.sourceIsoTo` | Need actual open partial homeomorphism, forward/inverse MapsTo and source/target containment |
| Differential source naturality | `LashofSourceChartDifferential.differential_square` | Retains actual source and fixed target Q |
| Relative comparison | `LashofComparison.exists_comparison_of_homotopy_equivalences` | Requires actual two inverse-homotopy pairs and actual two fibrations; produces exact prescribed full homotopy |

All those named signatures are compiled in `Targets.lean`, final exit0.
Mathlib's generic `ModelCategory/Instances` supplies pullback stability for
trivial fibrations in a model category; BrownLemma supplies factorization in
an already given model category. The pinned SSet `CategoryWithFibrations.lean`
explicitly still marks the Quillen model structure TODO and provides only
fibrations/cofibrations there. No right-proper model-category theorem was
located which directly applies to the current original SSet setup. Do not
introduce an unproved ModelCategory instance to bridge this gap.

## Exact geometric leaves and current closure

1. **CLOSED HERE:** the actual Mathlib `stereographic hv` maps the opposite
   closed hemisphere to `closedBall 0 2`, and its equator to `sphere 0 2`.
   Both original carriers lie in its source. The radius is two, since its
   actual inverse uses `(‖w‖²+4)⁻¹ • (4w+(‖w‖²−4)v)`.
2. **NEXT:** combine that exact angular chart with original radial coordinates
   and the unchanged free factor to obtain an open ambient chart on the
   original side×free space. Preserve the half as the thin carrier
   `closedBall 0 2 × {1} × closedBall 0 1`, and the equator with angular sphere.
   This makes the half compact-convex after the exact Euclidean coordinate
   identification. It is not a full ambient four-ball.
3. **REMAINING:** prove the actual regular equator-to-half restriction is a
   fibration (or provide the exact alternative descent hypotheses). Existing
   full-dimensional handle fibrations cannot be applied by erasing the thin
   radial coordinate. Formal equator-to-half restriction is already covered.
4. **REMAINING:** actual homotopy-equivalence descent for these original
   overlapping pieces, using the existing explicit GeneralComparison/Kan
   machinery and preserving both inverse homotopies. Index2 equator consists
   of two free disks; index3 equator is S1×D1 and itself needs overlapping
   charts. No half or equator comparison is declared proved yet.

No upper-level index2/index3 comparison, smoothing, or original Poincare
completion is claimed. The mathematical theorem is classical; these are
specific unclosed formalization obligations.

## Author update after the initial bounded map

The product-model obstacle above has since been closed by another Codex worker
in `original_handle_model_transport`, proof
`19e2e2447caf5afe78f40aaa08460ef8cd0e9317`: the actual compact-convex differential
comparison now covers original finite-dimensional normed spaces. Its local
Hilbert renorming preserves original topology, module, formal complex and
differential definitionally. This scope consumes that exact compiled terminal.

Leaves 1 and 2 are now closed here. `AmbientStereographicChart` constructs the
actual ambient angular-radial open chart and proves exact half/seam images.
`HemisphereSelfChart` composes the orthogonal coordinate equivalence back into
the original vector space and leaves the original free disk untouched. The
image of the original curved half is a proved compact convex thin carrier in
the same original source/model/target space.
`HemisphereDifferential.original_half_differential_homotopy_equivalence`
therefore transports the original actual differential, with both inverse
homotopies, using the genuine chart-pair isomorphisms and differential square.
`OriginalHigherHalves` proves four literal original index2/index3 positive and
negative half comparisons with no remaining comparison hypothesis.

The remaining consumer obligations are still original equator-to-half regular
restriction fibration and correct homotopy descent over the overlap. The four
half comparisons do not prove the complete attaching comparison.
