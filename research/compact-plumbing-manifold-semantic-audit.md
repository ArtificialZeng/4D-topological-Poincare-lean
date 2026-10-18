# Independent semantic audit: the whole compact plumbing atlas

Result: **pass; no defect found and no correction requested**. The reviewer did not edit any source or author-produced object file.

Frozen source: `research/compact_plumbing_manifold/CompactPlumbingManifold.lean`, SHA-256 `ddb02167de85c86307800fe4ff87478e25d036f02f497862e0f36e3e9224961c`. The complete final source was read, including the second-countability and regularity-zero endpoints. The actual cover, all four model-transfer families, complete Side atlas, collar product, and underlying quotient/collar constructions were also inspected. The review was followed by a fresh independent compilation and all-public axiom check.

## Exhaustiveness on the actual quotient

The type remains the actual `GlobalSelfPlumbing.Space negative`: the adjunction quotient of the actual local plumbing patch and the actual outside piece. Its existing topology is never replaced. Compactness and Hausdorffness are the previously proved properties of this actual quotient and actual attaching embeddings, not additional hypotheses of the final theorem.

`CompactPlumbingCover.space_cases` takes an arbitrary point of this quotient. A point in the actual `interiorSet` goes to the interior case. Otherwise it lies in its defined boundary complement. If it misses the entire retained compact outer collar, it is by definition on `Side`. If it lies in that collar, the actual collar map supplies an outside representative, and the proved collar membership equivalence gives **non-strict** base norm at least 2. The actual boundary predicate and the two closed-disk radius bounds then force base norm 3 or normal norm `normalRadius`. Thus the alternatives are exhaustive facts about actual points; no chart coverage, manifold recognition, or desired conclusion is assumed.

## Each branch has an actual chart

`interior_covered` uses the exact union theorem for the existing actual interior atlas. The Euclidean model is mapped into the strict interior of Mathlib's half-space by an explicit exponential normal coordinate with logarithmic inverse and three unchanged tangent coordinates. The model chart has full Euclidean source, so this conversion loses no actual interior point. Its lift is through the proved open actual interior inclusion. This covers all core points which are in that interior, including actual local axes and interior port points; it does not assume the entire core lies there.

`side_covered` first uses the proved inclusion of every actual Side point into the actual open collar target. The full Side atlas, which covers all Side points rather than only the periodic generator's neighborhood, times the actual half-open inward interval yields actual ambient half-space charts. The real inward time is the normal coordinate. Its source union is exactly the complement of the actual core and whole retained collar. Both signed ports are already included by the actual Side seam charts.

`retained_boundary_covered` handles the collar boundary representatives using actual physical norm bounds:

- If the base norm is 3 and the normal norm is strictly less than `normalRadius`, the actual base-face family applies. Its normal coordinate is the whole Cartesian open disk, so **normal zero is included**. In particular a core point on the retained outer base boundary is covered without an incorrect assumption that all core points are interior.
- If the base norm is 3 and that normal strict inequality fails, the closed normal-disk bound forces exact normal norm `normalRadius`. The actual corner family applies. Its explicit squared-quadrant model includes both faces, their intersection, and the origin; the inverse is genuinely continuous there.
- If the base norm is not 3, its closed-disk bound makes it strictly less than 3. The boundary alternative then forces exact normal norm `normalRadius`, and the normal-face family applies with the existing non-strict base lower bound 2. That family's actual Cartesian base annulus is `3/2 < norm(base) < 3`; hence **base norm exactly 2 is an interior point of its source**.

There is consequently no gap between the Side's strict base bound below 2 and the retained region's non-strict bound at least 2. A radius-two point with strict normal bound is already interior; one on the normal boundary is in the retained normal-face family. All chart images involved are open in the actual whole quotient, by proved open inclusions or full adjunction-preimage arguments; openness merely within a closed branch is not substituted for that property.

The corner, face, interior and collar model changes are actual continuous maps with actual inverses into the common `EuclideanHalfSpace 4`. The final existence theorem therefore produces an actual `OpenPartialHomeomorph` containing each arbitrary quotient point, with no coverage premise.

## Atlas, countability, and precise regularity

`chosenChart` uses choice only after `exists_chart` has been proved for every point. The `ChartedSpace` fields use exactly those actual partial homeomorphisms and their proved source membership. This records a new atlas on the existing topology, not a new topology selected to make the charts continuous.

`secondCountableSpace` installs that constructed atlas, uses the inherited second-countable topology on the concrete Euclidean half-space, and applies Mathlib's actual `ChartedSpace.secondCountable_of_sigmaCompact`. Sigma-compactness is supplied by the existing actual compact quotient. The library proof obtains a countable subcover of actual chart neighborhoods; it does not require the possibly uncountable original family of phase centers to be countable.

`isManifold_zero` has exactly regularity 0, under the constructed atlas. Inspection of Mathlib's corresponding instance confirms that it uses the regularity-zero transition groupoid for genuine partial homeomorphisms. This does not assert differentiability of the squared-corner inverse or any positive-order compatibility. Together with the already constructed compact Hausdorff quotient and the new countability and half-space atlas, the endpoint is the actual topological four-dimensional manifold-with-boundary structure of this single compact signed self-plumbing space.

The module does **not** prove smoothness, the required zero-framing comparison, manifold charts for an actual parent-child attachment edge, coherent infinite-stage gluing, Casson-handle Euclidean recognition, or the original Poincaré benchmark. Those further conclusions are not inputs to this result either.

## Independent verification

Official Lean `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, freshly compiled the complete frozen source into a separate reviewer `.olean`: exit 0, empty diagnostics. All 11 public declarations were queried from that independently compiled module: exit 0, only `propext`, `Classical.choice`, and `Quot.sound`, no `sorryAx`. Seventeen source and relevant dependency/API hashes remained unchanged. No frozen source or author object file was modified.

Exact commands, declaration list, separate compiled module, logs, and pre/post hashes are in `research/compact_plumbing_manifold_semantic/`. The separate audit of the exact open collar-target atlas is in `research/compact-collar-atlas-semantic-audit.md`.
