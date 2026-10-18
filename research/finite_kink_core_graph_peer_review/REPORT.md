# Independent finite-kink core graph review

Reviewer: geometry_replacement. No authorship of either reviewed source and no source edits.

Result: PASS for the stated actual core-image deformation and interval-quotient results. Both complete sources were freshly compiled by official Lean 4.35.0 into independent objects. All 48 public declarations were queried. Their axiom union is precisely `propext`, `Classical.choice`, and `Quot.sound`; no forbidden proof tokens were found. All 4,075 sources in the actual recursive import-header closure retained their hashes, matching the author's frozen closure exactly. Machine records are `evidence/verification.json`, with full queries in `evidence/AxiomAudit.lean`.

## Sources and dependencies

- `research/finite_kink_core_graph/FiniteKinkCoreGraph.lean`: `f250f89594ccf85c9ee1390905fdcaaca17a3691d6a13694f0f0d467208736ac` (29 public declarations).
- `research/finite_kink_core_graph/FiniteKinkIntervalQuotient.lean`: `07da263f59c38fdef4602a501ece7e32be5fec5c80b41415b340ca2587dd0ed3` (19 public declarations).

Fresh compilation prefixed this review's independent objects, then root's independently checked `research/finite_kink_core_peer_review/objects`. The final PASS record and frozen core-source hashes of that dependency review were explicitly checked; the dependency record is copied to `evidence/dependency-review.json`. Neither the author's graph objects nor its core objects were selected for these imports.

## Semantic findings

1. **Actual source map and fixed centers.** Graph lines 17–74 use the full real diameter of the genuine complex source disk. The projection is literal real part; its bounds follow from `abs_re_le_norm`. The affine homotopy remains in the convex disk and fixes the entire real diameter, hence every actual source center. No unproved retraction is a structure field.
2. **Descent through precisely the actual fibers.** Graph lines 76–121 define the image as `range (coreDisk sign)` with its actual subtype topology. The quotient map follows from continuous surjection of the compact disk onto the Hausdorff image. The exact previously proved `core_eq_iff` reduces every equal fiber to equality or one of the fixed center pairs, proving that the whole source homotopy respects it. Representative choice is made only after that proof. The joint continuity argument uses Mathlib's `IsQuotientMap.continuous_lift_prod_right`; its locally compact factor is the actual unit interval, so this is a valid product-quotient argument, not a slicewise-continuity substitution.
3. **Strongness and graph topology.** Graph lines 123–164 prove the zero endpoint, terminal range membership, and all-time fixedness on the actual graph image. The retraction and homotopy fields are assembled from these proved maps. The inverse of the derived homotopy equivalence is exactly the graph's subtype inclusion. The full diameter, including its outer tails, is retained.
4. **Exact interval quotient.** Interval lines 35–95 prove that the actual graph map has exactly the sign-independent relation identifying the two real centers of each kink and no additional pairs. Equivalence laws are derived from fibers of an actual all-false model, with no equivalence-relation hypothesis. The quotient map is continuous, injective, and surjective onto the actual graph image. Compactness of the interval quotient and the actual Hausdorff target justify the constructed homeomorphism. The displayed representative formula is exact.
5. **Zero kinks.** No part of the source homotopy requires `0 < n`. Interval lines 97–112 explicitly eliminate an element of `Fin 0`, reduce the relation to equality, and construct a genuine homeomorphism from the unpinched full diameter to the actual graph. The general compactness and quotient arguments also remain valid for this case.

No semantic defect or repair request was found. These two files establish an actual core-image strong deformation retract and an actual finite-pair interval quotient. They do not by themselves assert a whole four-dimensional space deformation, a bouquet/rank computation, preferred framing, or Casson-handle standardness; the reviewed statements do not require those conclusions as assumptions.
