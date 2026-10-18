# SideBoundaryAtlas: independent semantic audit

PASS for frozen SHA256 `c5b45bed5fbd644ae79042c6163c06ce65c391363ee8a80c71e426674f665541`. No author source edits and no edits to the frozen main 135-source collection.

The target is the actual `sideBoundary = boundarySet \ range(oldCompactCollar)`, with its inherited subtype topology. The range removed here is the entire old compact collar, including its inner edge at outside-base norm 2, not only the outer marking or a small generator neighbourhood. Its inclusion in the actual boundary is open because that complete collar range is closed.

Coverage is derived from actual quotient representatives. A local-boundary representative has both physical norms at least r in the closed cross. Either both long coordinates are strictly below R and the existing lateral chart applies, or the closed-cross equations force a genuine signed port with normal norm exactly r. The outside representative is forced below base norm 2 by avoidance of the entire old collar; since it is on the boundary, its normal norm is exactly r. Strict avoidance of both holes gives an outside chart, and equality at a hole gives the corresponding actual port. Both port types are covered by the already constructed actual boundary seam maps. Thus all representatives, not just points near the generator, enter one of the local/outside/two-seam regions.

The next parameter stage uses arbitrary angular centres. The actual circle point is recovered by choosing its argument as the centre and zero as the window coordinate; the scaled-radius windows cover each normal circle as well. The actual open model subsets and their open embeddings therefore cover every point in those regions, including any phase cut of an individually fixed window. Signed local parameters are inherited from the actual signed cross charts.

Every constructed chart image is separately proved to lie in Side. Local chart images avoid the old collar. Outside images use the strict norm-base bound below 2. On a seam, the low branch is local, while the high branch has base norm at most 1+R+width<2, so it also avoids the whole old collar. The proof then lifts actual open embeddings into the Side subtype and proves their ranges cover Side. The E3 atlas is assembled from these proved ranges; it is not an assumed coverage or manifold field. The finite-dimensional continuous linear model equivalence is an actual Mathlib continuous linear equivalence, and only the existing subspace topology is used. No smoothness or framing follows merely from this charted-space structure.

Official stable Lean 4.35.0 fresh direct-source checking exited 0 with an empty diagnostic log. A second file contains the full frozen source followed by all 49 public declaration/type axiom queries; it exited 0 with no warnings and only `propext`, `Classical.choice`, `Quot.sound`. The source and eight dependency hashes stayed unchanged. Evidence: `research/side_boundary_atlas_semantic/verification.json`, `FreshAxiomAudit.lean`, `kernel.log`, `axioms.log`.

## Exact collar connection

`HalfSpaceCollar.Time` and `LocalPlumbingInwardCollar.Time` are definitionally the same actual `Ico (0:Real) 1`. `HalfSpaceCollar.E3` is the same Euclidean E3 model as this Side atlas.

1. Install `CompactPlumbingAtlas.chartedSpaceSide negative`, then `HalfSpaceCollar.productChartedSpace Side`. This constructs H4 charts on actual Side×Time using the explicit H1×E3→H4 homeomorphism and the actual time strip.
2. Transfer this structure through the already proved `GlobalPlumbingInwardCollar.collarHomeomorph negative`. Its exact target is Q, the open complement of actual core union the whole old compact collar. This gives an actual H4 atlas on Q.
3. For each actual side chart e, `HalfSpaceCollar.collarChart e (isOpenEmbedding_collarToSpace negative)` is an ambient open partial homeomorphism into H4. Its source is exactly `collarToSpace '' (e.source × Time)`. The side-chart coverage and the actual collar inverse cover every point of Q with these ambient charts.

These links were also independently compiled as `research/side_boundary_atlas_semantic/ConnectionCheck.lean`, with five standard-axiom queries; metadata is `connection-verification.json`. This is deliberately only Q and its ambient chart family. Core points and the retained collar/corner regions are not included in that coverage, so this does not assert an atlas for the entire compact plumbing Space. Further assembly remains a separate obligation.
