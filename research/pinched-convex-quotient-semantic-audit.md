# Independent audit: pinched convex quotient

Result: pass. Reviewed frozen `PinchedConvexQuotient.lean`, SHA256 `aaeffd68e2fc5d3b69c7a73232fed67700a854ff2de0ab7344d05664072130d8`. No source edits were made.

The raw data supplies an actual convex subset of a real inner-product space, an actual continuous surjection to the target, and its exact fibers: only the two marked source points are identified. The new results require the actual map to be a quotient map. Neither compactness of the source nor Hausdorffness of the target is assumed or silently recovered.

The circle retraction descends the proved clamped orthogonal segment coordinate. The straight-line homotopy stays in the convex source, fixes both distinguished points, and therefore respects every actual fiber at every time. The quotient-map product descent gives joint continuity on interval × target; the interval is locally compact, so this use does not demand compactness of the convex source. The connector segment is pointwise fixed throughout, giving the stated strong marked-circle retraction.

The homotopy equivalence uses exactly the marked connector-circle map as its inverse. Nullity of the composite with that circle implies nullity of an arbitrary target map by composing the actual retraction homotopy; no generation or nullity conclusion is a raw-data field.

Independent direct-source Lean check: exit 0, zero warnings. All four public declarations were queried and use only `propext`, `Classical.choice`, `Quot.sound`. The new source and its compact-case dependency stayed unchanged. Evidence is in `research/pinched_convex_quotient_semantic/`.
