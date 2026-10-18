# Independent semantic audit: actual interior atlas

Result: pass. Reviewed frozen `GlobalPlumbingInteriorAtlas.lean`, SHA256 `cd52a295148d298739ce4c5e0890a2ae41d2d8f0bb86b9a1b4f73c6cba4c949e`. No source edits were made.

The local-piece split uses the actual physical closed-cross bounds. If a point has an interior normal coordinate but is outside the strict cross, its long coordinate is forced to have norm exactly `portRadius`; on the right port the actual signed twist is inverted, preserving the original marked port parameter. The outside-piece split uses the actual exclusion of both open holes to force equality at one inner circle when a strict hole margin fails. These are genuine exhaustions of the two intrinsic-interior pieces.

All four maps land in the actual intrinsic interior. The seam high branch also proves the outer disk bound strictly, using the concrete `1/4 + 1/32` source margin. The full cover uses the exact previously constructed port representatives, not a cover assumption.

Each chart is an actual open embedding into the existing quotient and then into its open interior subtype. The ambient real-linear equivalence identifies `Complex × Complex` with real Euclidean four-space. The source coordinate partial homeomorphism has full source; `lift_openEmbedding` therefore gives source exactly the actual chart-map range. The four ranges cover every point. `chartedSpaceInterior` supplies a `ChartedSpace` on this existing subspace topology with no atlas or manifold field as an input.

Scope: this establishes a four-dimensional topological atlas on the intrinsic open interior. It does not assert smooth compatibility, a rounded compact boundary, or a global attaching framing.

Independent direct-source Lean check: exit 0, zero warnings. Eight central declarations, including both boundary splits, full cover, seam membership, open chart embedding, chart source, full atlas cover, and `chartedSpaceInterior`, were queried: all use only `propext`, `Classical.choice`, `Quot.sound`. The five checked source/dependency hashes stayed unchanged. Reproducible evidence is in `research/global_plumbing_interior_atlas_semantic/`.
