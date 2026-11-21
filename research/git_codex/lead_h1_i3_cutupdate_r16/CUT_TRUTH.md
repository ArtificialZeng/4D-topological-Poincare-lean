# Truth check for the frozen cut-update statements

## Result

Both frozen statements quantify over arbitrary `ExchangeState` values. As
stated, each is false on complexity-one inputs. The issue is in
`ExchangeGeometry` in `I3CExchangeState.lean`. Its disk fields constrain
the shape and location of the reads. Its boundary fields constrain their
two edges. No field identifies the lower edge with `presentation.mark i.path`
or even its homotopy class. The `retained` implication has an antecedent that
is false as soon as one disk has a point outside the tail.

## Counter-instances

Fix an actual `OriginalRealization U` and write `W` for its capped
cylinder. The following construction uses smooth coordinate charts of its
actual strata. Both physical faces are path connected, by the contractibility
of the ambient cylinder and the two given retractions. Both are noncompact.
The cap is homeomorphic to Euclidean four-space. If the bottom were compact,
its proper retraction would make the cylinder compact, contradicting the
proper cap inclusion.

Choose a band `B = H1.band R m b` that contains a small product chart at
each physical face. For example take `m = 0`, choose points on the two
faces above the fixed lower level using properness and noncompactness, and
then take `b` large enough. The band has compact closure. Choose another
small product chart at the top face whose closure misses the band. In its
interior put a standard unknotted `S³` in a 5-ball and remove its open
tubular neighborhood `H`. Take `H` to be the inverse image of a sufficiently
small open round disk about zero under the smooth normal pair
`(‖x‖² + t² − 1, t)`. The closed tubular region lies in the interior of the
chart and its boundary is a regular level. The ball, its meridian and a
whisker from the top face to that meridian all miss the band. The
whisker and meridian miss (H).

In the band remove one further small coordinate ball for the interior
example, or one small relative half-ball centered at the bottom face for
the half example. Let (X) be the complement of the two open removed
regions. Both removed regions have smooth frontier, and the half-ball's
frontier is transverse to the physical face. Smooth signed local defining
functions, made strictly positive away from the disjoint frontier collars,
give `NeatFrontier U X`. All of (X) is path connected and noncompact.
Each physical face of (X) is path connected and nonempty. In the half
example the bottom loses just an open 4-ball. The path connectedness claims
follow by detouring through the connected boundary of each of the removed
tubes or balls, inside its coordinate chart. These give `InvUpTo 2 n X`.

The exterior of the unknotted `S³` in `S⁵` is `D⁴ × S¹`:
in `S⁵ ⊂ ℝ⁴ × ℝ²`, keep `‖y‖ ≥ ε` and use `(x, y / ‖y‖)`. Removing a small exterior
5-ball from it preserves its fundamental group. Gluing into (W) across
the enclosing `S⁴` thus gives `π₁(X) ≅ ℤ` by van Kampen.
The cylinder is contractible, and deleting the extra ball or half-ball
preserves the fundamental group, by gluing across a sphere or hemisphere
using collars. Choose one mark on each physical face by whiskering a
meridian to that face. These two marks span in the exact `RelativeWord`
sense. Connect arbitrary endpoints to the chosen basepoint by side paths
and represent the resulting based loop by a power of the marked meridian.

Choose the two geometric disk reads independently of these marks. The
bottom disk in bottom coordinates has planar coordinates (a z) and
depth `ℓ(1 − ‖z‖²)²`, for `‖z‖ ≤ 1`, with
small `a, ℓ > 0`. Keep the other coordinates fixed. Its boundary is
entirely on the bottom and its open disk in the physical interior. In the
interior example center the dummy ball at the image of (0) and choose
its radius smaller than `ℓ`. The squared distance to the center is
`a²r² + ℓ²((1 − r²)² − 1)²`, strictly increasing for (0<r<1).
There is exactly one regular level circle, and its Jordan disk is the
literal interior cut. The accepted cut request producer supplies the
matching sign and core for this cut.

In the half example center the dummy half-ball at the image of an
interior point of the upper semicircle and choose its radius sufficiently
small. The squared distance on the disk is
`a²‖z − z₀‖² + ℓ²(1 − ‖z‖²)⁴`.
At `z₀` its quadratic term is positive definite. In a neighborhood of
`z₀` the distance function is strictly convex, and
compactness excludes every remote point for a sufficiently small radius.
The sphere boundary crosses the distance level exactly twice, both in the
upper semicircle, since its depth term vanishes and the planar distance to
(z_0) is strictly monotone on the two short sides. These crossings are
regular. Between them the distance level contributes exactly one smooth
arc in the disk. Its two endpoints, the upper interval and the subdisk on
the dummy half-ball side give `BoundaryCut`. The lower semicircle stays
strictly in (X).

Use a small top disk wholly inside (X), disjoint from the first disk,
for the second mark. The two real disk embeddings are smooth, full rank
because of their planar projections, and transverse to the specified
levels. Make the depth formula smooth and bounded on the whole parameter
plane by cutting it off outside a neighborhood of the closed disk. A
bounded plane chart read gives the required globally smooth upper arc on
the literal physical side. Taking the input and result reads equal and
the phase constant supplies the DGP collar fields. Choose their open
moving sets inside `B ∩ interiorStratum U`. The bottom disk has points
outside (X), so the required old `retained` implication holds. These
are complexity-one states and the two requested kinds of cut.

There is a continuous circle-valued map on `W \ H` which is
constant outside the far chart and has degree one on the specified
meridian. An explicit chart formula before normalization is
`(‖x‖² + t² − 1, t)` in the far interior 5-ball with coordinates
`(x, t) ∈ ℝ⁴ × ℝ`. Its zero set is the unknotted
sphere. Near the outer chart boundary the first coordinate is positive,
so interpolate this pair to `(1, 0)` there before normalizing. The
interpolation stays in the right half-plane. On a fiber of the tubular
coordinates the pair reads the normal polar coordinates. Its normalized
restriction to a meridian is the identity of the normal circle with its
chosen orientation. The map is constant along both physical faces, and
adding a whisker does not change the winding. Every (Y) equal to (X) off (B)
contains that same loop and misses (H), so its loop cannot be
homotopic within (Y) to a path on the top face.

For every chosen support of either frozen leaf there is an actual handle
result. The preservation theorems give `InvUpTo 2` for these results.
Both one-move and two-move outcomes equal (X) off (B). Strict decrease
from one forces zero new contours, so the existing zero theorem gives
`SettledExchange`. A settled presentation supplies side representatives
by induction on `RelativeWord`. This contradicts the winding obstruction.
The argument uses genuine results of both support types.

## Minimal protection needed against these examples

Require every presentation mark to have an in-tail homotopy to its
associated lower disk edge after adding whiskers within the specified
physical side. The whiskers allow the lower edge to have different
endpoints. This is `I3U.DiskMarkComparison`. The far-chart map is constant
on the band and both sides, so the image of each linked mark is homotopic
to a constant path. Induction on `RelativeWord` then rules out a
presentation spanning the far meridian in either counter-instance.

The actual anchored comparison comes from the three successive lower-edge
homotopies and the longitude reparametrization. The theorem
`anchored_embedded_batch_disk_mark_comparison` identifies the literal disk
read. Requiring the comparison in each new state allows it to be used on
the next step. Once a disk is retained, its parametrizing square gives a
homotopy of the same mark to a physical-side path.

The contradiction is formalized by
`interior_cut_update_conflicts_with_band_obstruction` and
`half_cut_update_conflicts_with_band_obstruction`. The theorem
`band_side_obstruction_of_loop_image` turns a continuous detector on a
set containing the old tail and the band into the required persistent
obstruction. The coordinate construction of the complete meridian examples, including the spanning
presentations, is given above as a mathematical proof. Those two complete
instances are not bundled as Lean terms.

## Exact edge checks and actual producers

The interior cut is strictly inside the parameter disk, so it cannot
equal its whole boundary. Its ambient image also misses the ambient
image of the parameter boundary by injectivity. Both cut types force
positive complexity. At complexity one a decrease forces zero and gives
settled side representations. Removing a core may disconnect the part of
a disk that lies in the tail. The source disk read itself stays defined
on the entire parameter disk; the appropriate comparison counts its
frontier components, not components of its intersection with the tail.

The actual marked disks give individual admitted collars through
`actual_admitted_annulus_of_prepared_pair`,
`actual_admitted_collared_disk` and
`original_disks_produce_anchored_collars`. An actual embedded batch gives
the exchange geometry via `AnchoredEmbeddedBatch.exchangeGeometry`.
The current full state producer
`initial_exchange_state_of_collars_and_finite_contours` additionally
uses `DisjointAnchoredCollarsLeaf R` and
`AnchoredContourFinitenessLeaf R`. A selected isolated contour gives
`interior_request_of_actual_circle_cut`; the round cylinder provides its
radius-(1/2) request and a genuine exact-site result.
