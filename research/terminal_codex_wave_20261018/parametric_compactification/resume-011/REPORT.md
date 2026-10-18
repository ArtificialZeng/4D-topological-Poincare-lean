# Independent review of the actual index-two derived-cell pair

**PASS for the frozen bounded topological pair result. No mathematical
blocker found.** I authored none of the fourteen task sources. I read all
fourteen whole bodies (2,119 lines), all six freshly compiled reference
bodies (705 lines), and the actual statements/proofs of the geometric
recognition results used. This is an independent review for root's
acceptance decision, not root acceptance or canonical integration.

The exact author final-freeze SHA256 is
`6bb59ea48075b8adb692b549514476b9c759402f6a80bd417cfbeb89381c3a25`;
its verification SHA256 is
`1117c947328e1d483e65e4c23004aac88139066b849c6ae401e971df1a0eff69`.
All 190 regular artifacts in that frozen manifest and all twenty literal
source hashes were checked. `HANDOFF.md`, `REPORT.md`, `source.md`,
`problem.md`, both author freeze manifests, final verification and build
environment were read. The exact source/read inventory is in
`SOURCE_FREEZE.json` and `reference-and-source-review.json`.

## Exact output and input scope

`exists_indexTwo_derived_pair` takes a finite actual geometric simplicial
complex `K` in a finite-dimensional real normed ambient space, an actual
face `s`, `IsCombinatorialManifoldWithBoundary 4 K`, `s.card = 3`, and
`s ∉ (boundaryComplex 4 K).faces`. In particular it applies in the original
`FourSpace = EuclideanSpace ℝ (Fin 4)`.

Its constructed homeomorphism has source the product of the two actual
Euclidean round closed unit two-disks and target the **same original**
`(derivedNeighborhoodCell K s).space`. Both the pointwise attaching-set
iff and the image equality identify the entire first-factor unit sphere
times the entire second disk with the original `lowerTrace K s`.

No product/pair map, source homeomorphism, collar, unknotting assertion,
four-dimensional Schoenflies hypothesis, boundary identification, inverse
continuity, expanded chart or desired deformation is a caller input.
The combinatorial manifold is expressly allowed to have boundary. No
boundaryless finite nonempty four-dimensional ambient hypothesis is
inserted.

The stronger `ActualFourDimensionalHandlePair` is only a proposition
definition recording an all-index **PL** target. No proof of that predicate
is supplied or assumed here. The rational generic product is proved to be
a genuine topological homeomorphism; this review does not call it PL.

## The original cell, trace and lower/upper flag geometry

The reference `derivedNeighborhoodCell K s` is the actual star complex of
the second derived complex at `s.centroid ℝ id`. Its equality with the
dual vertex cell in `L = barycentricSubdivision K` is an existing proved
identity, not an abstract replacement of the carrier.

`DerivedHandlePair` defines `lowerTrace` from the original cell and the
union of the original cells of all proper nonempty faces of `s`. It proves
that this equals the intersection with the whole preceding cardinality
filtration. In the reverse inclusion, an actual nonempty cell intersection
forces the two original faces to be comparable; the strictly smaller
cardinality rules out the wrong direction. Thus unrelated lower cells do
not contribute an unaccounted part of the attaching trace.

`DerivedHandleLink` proves equality of geometric complexes between the
actual link of `v = s.centroid ℝ id` in `L` and the internal join of
`barycentricSubdivision (simplexBoundary s ...)` with `upperLink K s`.
An original face flag containing `s` splits strictly below and strictly
above it. Conversely the two flags combine after inserting `s`. Centroid
injectivity for actual faces excludes accidental identification of their
vertices. Both directions allow either side to be empty, so the equality
does not lose endpoint faces.

`IndexTwoFactors` and `ConeSplitGeometry` use these actual pieces to form
cones at the same original `v`. They prove the cones are subcomplexes of
that same `L`, their vertex sets intersect only at `v`, and every face
containing `v` splits into the actual lower and upper parts. Both vertex
filters are genuine cone faces. Conversely a union of any lower and upper
cone faces is a genuine face of `L`. These facts supply the support
separation and projection geometry later; they are not caller-supplied
product certificates.

## Global coordinate characterization and real projections

`DualCellCoordinates` proves globally that a point belongs to a dual
vertex cell iff it belongs to the original complex and the center's
barycentric coordinate dominates **every** coordinate. A dominating
coordinate is positive: a nonempty carrier face has positive weights
summing to one. Coordinates outside a containing face are zero.

It also proves that the entire actual upper-link base of a dual vertex
cell is characterized by a tie with some other coordinate. The reverse
direction uses an actual common carrier flag of the two dual cells;
positive equal coordinates ensure the other vertex is genuine. The
specialization to `lowerTrace` is exactly a tie with the centroid of a
proper nonempty original face below `s`.

`DualCellProjection` constructs the two projections as normalized finite
barycentric moments over the actual cone vertices. A positive center
coordinate proves each mass is positive. The proved face-filter geometry
puts the projected point in the actual cone, and scaling the maximum
condition puts it in the actual dual factor. Neither projection landing
nor positivity is assumed. Finite barycentric moments reconstruct points
and make their complete coordinate functions injective on the complex.

## Rational recombination and both inverse identities

For actual factor points `y,z`, put
`a = coordinate(v,y)`, `b = coordinate(v,z)` and `d = a+b-a*b`.
`DualCellRecombination` defines the actual ambient expression

`d⁻¹ • (b • y + a • z - (a*b) • v)`.

The center coordinates are positive and at most one. In particular,
`d = a + b*(1-a) > 0`. The proof constructs its full coordinate vector,
proves all weights nonnegative and summing to one, and proves the moment
equals that displayed rational expression. Its center coordinate is
`a*b/d`; at every other vertex, separated supports give domination by
that center. `ActualDualProduct` supplies the common face and support
separation from the actual cones, hence proves membership in the same
original derived cell.

For a point `x` of that cell, the actual projection masses satisfy
`m+n = 1+c`, where `c` is its positive center coordinate. Each relevant
vertex is counted once, except the shared center, counted twice.
`DualProductInverses` uses the resulting denominator identity
`(c/m)+(c/n)-(c/m)*(c/n) = c/(m*n)` to show recombination of the two actual
projections is literally `x`, by its complete barycentric coordinates.
All cancellations have proved nonzero masses and positive center.

For the other inverse identity, recombination scales all lower-cone
coordinates, including the center, by `b/d`, and all upper-cone coordinates
by `a/d`. Nonzero common scaling cancels in the normalized mass/moment
projections. Projection of an actual cone point to itself is proved.
Consequently both projections of the recombined point are literally the
original `y,z`.

`actualProductEquiv` uses precisely those functions and inverse identities.
Forward continuity follows from the finite-complex continuous barycentric
coordinates and the proved nonzero denominator, on actual factor points.
There is no assertion of coordinate continuity outside the complex.
Both factors are compact actual finite polyhedra; the original cell is
Hausdorff. Thus the constructed continuous equivalence is a homeomorphism.
Inverse continuity is derived from closedness, not input. This generic
product construction needs only finite `K`, a genuine face and the stated
finite-dimensional ambient structure, rather than the manifold hypothesis.

## Entire attaching trace and two-ball recognition

`ActualProductTrace` proves the full trace iff, for every upper-factor
point: recombination belongs to `lowerTrace K s` iff its lower-factor
point is in the actual upper-link base of the lower cone. It uses the
nonzero scalar `b/d` on both the lower center and every proper-lower-face
coordinate. Thus the tie condition is transported in both directions,
including all ties on all boundary faces.

For `s.card=3`, the lower link is the actual subdivided triangle boundary,
a PL one-sphere by the explicit affine simplex-boundary theorem. For an
interior triangle of the four-manifold-with-boundary, the actual upper
geometric link is a PL one-sphere: the manifold link theorem gives the
sphere/ball alternatives, and membership in the boundary complex would
follow from the ball alternative. The given interior-face condition
excludes it. The actual upper link is PL homeomorphic to that geometric
link by the existing radial construction.

Coning these one-spheres gives actual PL two-balls. Applying the proved
dual-cell ball theorem in each actual two-dimensional cone gives the two
actual factors as PL two-balls. This uses the actual cone geometry, not a
four-dimensional ambient unknotting argument. The reference cone theorem
extends the supplied lower-dimensional sphere parametrization radially
and proves both inverse maps; its geometric hypotheses are constructed
from links, not supplied by the terminal caller.

The complete lower-factor boundary is identified with its actual
upper-link base. The reference `ConeSphereBoundary` proves the entire
boundary-complex image equality using the actual cone extension and the
standard simplex boundary theorem. Therefore a lower-factor simplex
parametrization maps its **whole** standard boundary exactly to that base.
The lower bound does not discard individual edges, vertices or corners.

`exists_indexTwo_standard_pair` composes those two actual parametrizations
with the rational product homeomorphism. `exists_indexTwo_derived_pair`
then uses the existing actual simplex-to-normed-ball homeomorphism. Its
boundary theorem is an iff for the whole sphere; it is proved using the
full coordinate-simplex frontier and convex gauge normalization. The
target factors here are the literal Euclidean two-dimensional round
disks. Surjectivity of the final `H`, together with the pointwise iff,
proves the exact entire image equality `H(S¹×D²) = lowerTrace K s`.
This is the first-factor attaching boundary, not a claim that the whole
boundary of `D²×D²` is that attaching subset.

## Nonvacuity in the original R4

`NonemptyIndexTwoExample` constructs a five-point affine basis in the
original `FourSpace`, takes its actual finite vertex set `T`, proves
`T.card=5` and affine independence, and forms its genuine geometric
four-simplex. The simplex is a PL four-ball and therefore a combinatorial
four-manifold with boundary. Its actual barycentric subdivision retains
that property and is finite.

Two distinct original vertices give the flag consisting of their chosen
singleton, their containing edge, and the full `T`. Its three centroids
are pairwise distinct by face-centroid injectivity, giving an actual
triangle of the subdivided complex. The full simplex's centroid is an
interior vertex after subdivision, by the actual boundary-under-subdivision
theorem. A triangle containing it cannot be in the boundary subcomplex.
Thus all finite/manifold/face/cardinality/interiority inputs are proved
for an actual nonempty example in R4, before applying the pair producer.
Classical affine-basis choice is used; rational numerical coordinates are
not claimed. No pair-map witness is hidden in that choice.

## Reference extraction and recognition provenance

The extracted coordinate module is legitimate, bounded reuse. I compared
its entire mathematical body with original reference lines 17–319, trimming
only outer whitespace. They are byte-identical, with body SHA256
`68d8e4a68e4490d004e4d553f8e25bf74f6bf08e41284ae99a31ffb1bb997d79`.
The full original reference source has SHA256
`109c1a4b97afeb0099e78f631c3426684b9743d25ea8e8de8f4eeaaea45f63db`.
Only the imports, namespace placement and explanatory header change.
The copyright, contributor attribution and Apache 2.0 statement correspond
to the reference header. `coordinate-extraction-review.json` records this
independent comparison.

The reference failure at line 677 is in an unrelated fundamental-group
quotient-cast theorem, far beyond the extracted prefix. I read that literal
tail and its frozen diagnostic. This review does not claim to have
recompiled that failing full module. Its name is absent from both the
recursive header inventory and actual native loader. No partial object
from the failed module, tail theorem, new axiom or replacement assumption
is loaded. The complete extracted local module is independently compiled
and audited with every other fresh owner.

All six actual uncached references were read completely and freshly
compiled unchanged: DerivedNeighborhoodCells, BallInterior,
BallRegularClosed, ConePairExtension, BallStarring and ConeSphereBoundary.
The recognition read also covered the actual PL ball/sphere definitions,
manifold-with-boundary and boundary-face definitions, upper-link radial
homeomorphism, simplex ball/boundary parametrizations, cone extension,
subdivision/interiority and boundary-image proofs, and simplex-to-round-ball
frontier normalization. Exact read ranges and current source hashes are
listed in `reference-and-source-review.json`. This is not a claim to
re-review or rebuild the entire old library.

## Independent native evidence

The official compiler is Lean 4.35.0, arm64 Darwin, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The independent runner was
mechanically adapted from the frozen author plumbing, with all outputs
and controls redirected into resume-011, stronger exact physical-cache
checks, no author-directory writes, and no development fallback. The
mathematical review above is independent of that plumbing.

The task/reference output starts empty. All fourteen task sources and the
six actually missing reference sources are compiled whole with explicit
own `-o` paths. Every fresh output is a regular file from this review's
prefix; all twenty logs are empty, with zero diagnostics. All twenty
fresh object hashes are byte-identical to the author frozen objects.

| Fresh source class | Whole sources | Native owned declarations |
| --- | ---: | ---: |
| Task sources | 14 | 174 |
| Unchanged uncached reference sources | 6 | 53 |
| Total | 20 | 227 |

The native audit sets `setExporting false` and checks every constant owned
by every fresh module, including private, generated and command-helper
names. The measured census is 167 noninternal/public and 60 internal
declarations; zero private names occur in this particular census. There
is no public-name filter. All 227 owner/name/internal/private/axiom-set
records match the author census exactly. Native `collectAxioms` permits
and observes only `propext`, `Classical.choice` and `Quot.sound`. New
axioms, unsafe, partial and `implemented_by` declarations are rejected.

The actual loader and recursive source headers agree on 5,388 modules:
20 fresh and 5,368 reused native modules. Every old literal source and
physical object path/hash matches both the frozen author receipt and the
root-accepted canonical750 `integration-relative-foundations` evidence.
No prior research object is reused. The own prefix has 1,412 read-only
symlinks for the actually selected old DifferentialGeometry artifact
families, needed for Lean's package-prefix search; their physical targets
are the exact native cache files. They are separately inventoried. The
twenty fresh sources never use symlinks or author/development objects.
Earlier development runs involving 69 reference modules are not the final
closure and were not reused.

All 57,270 independent source/object/native-family/compiler/configuration/
receipt locks are unchanged before and after the gate. The author's
57,097 locks share 57,096 paths with this run, all matching. Its one omitted
path is the older input environment receipt; this review instead reads
the frozen final author environment, with identical native prefix order.
There are 174 additional review/frozen-author evidence locks. The exact
set differences are in `evidence/provenance-and-census-comparison.json`.
No count was forced to the author's expected value.

All raw logs, owner/declaration lists, source inventory, actual selected
and physical loader paths, accepted-cache provenance, before/after locks
and fresh artifact hashes are preserved. There was one independent gate
attempt and no failed Lean invocation. The author-recorded unused tail
failure is retained separately and attributed. A final read-only recheck
and full regular-artifact plus native-symlink freeze complete this review.

## Consumer boundary

This supplies the actual closed index-two derived-cell attaching pair for
the finite-handle E–K geometry. It does not by itself supply the expanded
open chart and old fixed attaching collar required by the separately
accepted `exists_actual_indexTwo_handle_step`. The thickened ambient
embedding of property (4), expanded open-star chart extension, other-index
standard pair results, and the larger all-index PL predicate remain open
in this batch. Subsequent all-index/open-chart sources are absent from
the imported closure and were not reviewed.

No finite fragmentation, full E–K, Lees/S2, smoothing existence or original
four-dimensional Poincare completion follows from this bounded node alone.
All previous sources and evidence remain unchanged. Root accepts the
independent result separately.
