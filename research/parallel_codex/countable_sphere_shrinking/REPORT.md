# Countable singular values and sphere shrinking

The four public theorems in `CountableSphereShrinking.lean` connect the actual
finite-large-fibers hypothesis to the existing absolute and relative sphere
shrinking results. A countable subset of a topological four-manifold has the
required flat-cell neighborhoods: choose an embedded Euclidean chart and a
radius outside the countable set of norms of its obstacle preimage. This keeps
the entire closed cell in the requested neighborhood and its entire boundary
disjoint from the obstacle.

Finite large-fiber sets at every positive threshold imply countably many
singular values through the existing metric filtration. Nowhere density is
still a separate hypothesis. The relative conclusion preserves the original
map over a specified closed regular target subset.

Author verification passed on official Lean 4.35.0: one complete source freshly
compiled with no diagnostics; all four public declarations use only
`propext`, `Classical.choice`, and `Quot.sound`. The evidence records 4,968
source headers and reuse of 4,967 old package/reference/canonical objects,
with hashes unchanged. This is not a full transitive source rebuild or a
latest-version verification. See `bundle-evidence/verification.json` and
`bundle-source-freeze.json`.

Independent review passed in the adjacent
`countable_sphere_shrinking_peer_review` directory: one fresh source, all four
public declarations, no diagnostics or author-object fallback. This result addresses
consultation-010 correction W2. It does not construct the geometric design,
gap quotient, beta map, Casson standardness, or the original Poincare theorem.
