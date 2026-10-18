# Actual boundary identification and chart restrictions

Both research modules are frozen, use the original research import chain, and were checked with official Lean 4.35.0. No main 147 module, original reference, or rc3 snapshot was edited.

`HalfSpaceBoundaryRestriction.lean` constructs the actual zero normal hyperplane in H4, its homeomorphism to E3 (tail projection, zero insertion), and the restriction of any compatible actual H4 chart to an actual subset B. The source and target are actual open subsets of B and E3. The map and inverse are explicitly derived from the original chart and its inverse; continuity and both inverse identities are proved. `boundaryChart_source` is exactly Subtype.val-preimage of the original source; `boundaryChart_target` is exactly zeroInsert-preimage of the original target. A nonempty boundary-source witness is required only for Mathlib's total-function partial-homeomorphism convention, and is derived geometrically for every consumer chart.

`CompactBoundaryIdentification.lean` proves `collarChart_normal_zero_iff` and `collarChart_compatible` on the complete actual Q ambient-chart source. Source membership places the point in Q, so a boundary point is on the actual Side and has height 1; conversely normal zero means 1-height=0, and the already proved actual height-one criterion gives boundary membership. No centre-only or assumed boundary-chart argument is used.

`cornerChart_normal_zero_iff` and `cornerChart_compatible` lift the existing exact corner parameter identity to every point of the actual ambient chart source. Every corner boundary-source nonempty witness comes from the actual halfCornerCenter, whose zero height is proved using the existing explicit coordinates.

`collarBoundaryChart negative i` and `cornerBoundaryChart negative c d` are genuine E3 open partial homeomorphisms on the physical BoundarySpace, with exact source/target/apply formulas. Side points are covered by actual collar boundary charts; physical double-endpoint outside points are covered by actual corner boundary charts. The entire union of collar boundary-chart sources equals the physical boundary preimage of Q.

Stable consumer endpoints:

- `exists_collarBoundaryChart negative x hxSide` returns an actual E3 chart with x in its source.
- `exists_cornerBoundaryChart negative x p hp hbase hnormal` does the same for an actual outside representative p of x, with base norm 3 and normal norm r.
- The indexed variants and the source-level `Compatible` theorems are public for further assembly.

There is no E3 ChartedSpace hypothesis on the whole physical BoundarySpace. This pair does not assemble a whole-boundary atlas or establish smooth compatibility, framing, an attachment manifold, or an infinite Casson handle. Those are separate consumers.

Validation: both actual source-to-olean checks exited 0 with empty diagnostic logs. All 24 helper and 19 consumer public axiom queries passed without warnings using only propext, Classical.choice, Quot.sound. Nine source/dependency hashes stayed unchanged; exact statements, hashes, and results are in verification.json. The only helper import change made during development was canonical-to-research HalfSpaceProduct, before this final freeze; mathematical definitions and proofs were unchanged by that import conversion.
