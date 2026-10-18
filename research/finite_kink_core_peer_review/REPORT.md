# Independent review: arbitrary finite-kink core disk

Root read both complete frozen sources and independently compiled them to
`objects/` with official Lean 4.35.0. All 46 public declarations passed the
transitive axiom queries with only the standard three axioms. Source diagnostics
are empty; no forbidden token or unresolved import was found. All 4,102 tracked
source/configuration hashes stayed unchanged, including the 4,069 actual
import-header sources. No author source was edited. The exact commands and
hashes are in `evidence/verification.json` and its companion logs.

The source is the single actual closed complex disk of radius `4(n+1)`. Its
closed cover has exactly `2*n+1` indices: the actual outside base and the two
closed holes for each of the `n` local pieces. Distinct holes are disjoint by
the proved center separation. On each outside/hole overlap the distance is
exactly the port radius, giving an actual port representative at normal zero.
The adjunction coherence then proves equality of the piece maps. Closed-cover
pasting therefore constructs the continuous disk map, including every seam;
no core-map or pasting-compatibility premise is supplied.

The fiber proof treats every possible pair of cover pieces. Outside/outside
equality uses the actual outside embedding. Outside/hole equality is lifted
through the complete adjunction equality criterion; the local axis/port
equation recovers the same physical source point. Hole/hole equality first
forces the same local-piece index by the sigma embedding. On a fixed axis it
is injective; on opposite axes the actual crossing criterion forces both
normal source coordinates to zero. Thus the only unequal source points with
equal images are the displayed same-kink center pairs.

The centers are injective, strictly inside the source disk, and number `2*n`.
Their double values are injectively indexed by `Fin n`, and each full inverse
image is exactly its two distinct centers. All other points are injective.
The outer circle is exactly the zero section of the actual retained outer
mark. For `n=0`, the double-pair alternative is impossible and the whole core
map is injective. No nonempty-index assumption is introduced.

This establishes the actual finite core and its complete fibers. It does not
establish smooth normal data, the preferred zero framing, a standard handle
pair, ambient tower insertion, or the original four-dimensional endpoint.
