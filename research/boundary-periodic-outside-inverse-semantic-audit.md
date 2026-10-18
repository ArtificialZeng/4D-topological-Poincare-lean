# Independent audit: BoundaryPeriodicOutsideInverse

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryPeriodicOutsideInverse.lean`.
SHA-256: `df890517d870f94f4c1001e3f7439a91d250a1148e9af5179e7255620a7adf17`.

## Actual derivative and actual inverse function theorem

`planarMap(t,u)` is exactly the actual previously constructed complex
Bezier family `gamma(t,u)`. `planarDerivative` is its actual real Frechet
derivative at `(t,0)`, rather than a matrix stored as an assumed derivative.
The globally proved real C-infinity regularity gives both its actual
Frechet derivative and its strict Frechet derivative.

`planarDerivative_first` composes that derivative with the actual curve
`s -> (s,0)`; `planarDerivative_second` uses `u -> (t,u)`. Composing each
with real and imaginary projections and uniqueness of the actual
one-variable derivatives identifies the two columns with the four
previously proved partial derivatives. Thus the nonzero determinant is
the determinant of the actual derivative, not an unrelated formal matrix.

`injective_planarDerivative` expands a vector in the two coordinate basis
vectors. Its two zero component equations yield the usual determinant
times each input coordinate. The previously proved strictly positive
`coreJacobian` on `[0,1]` makes both input coordinates vanish.
Source and target have actual real dimension two, so the linear map is
also surjective. The continuous linear equivalence is constructed from
this actual bijective derivative.

The strict inverse function theorem therefore yields
`planarLocalChart`, an actual open partial homeomorphism whose forward
map is precisely the original `gamma`. Its produced open source contains
`(t,0)` for every closed-interval time, including both endpoints.
`exists_planar_openEmbedding` states the resulting open embedding of the
original map on that open neighborhood. No local injectivity or inverse
chart is assumed as input.

## Actual three-dimensional outside boundary chart

`phaseShear` is a genuine triangular homeomorphism on real three-space.
It preserves the planar coordinates and changes the last coordinate by

```
v -> v + epsilon*u*(smoothstep(t)-1/2).
```

Its displayed inverse subtracts the same term, since the first two
coordinates are unchanged. The actual normal phase is consequently
`pi/2+v+epsilon*u*(F-1/2)`, algebraically the same cubic phase formula
used by the actual periodic family. This audit checks formula compatibility;
the module does not itself state a separate cross-module family equality.

`planarInteriorDomain` intersects the inverse-function source with the
preimage of the actual strict outside base set. Both restrictions are
open. Its actual planar map is proved openly embedded after restriction
and codomain restriction; this is not inferred from mere continuity.

`outsideDomain` further pulls back the product with a short angular
window under `phaseShear`. Combining the actual planar open embedding,
the actual normal-radius phase-window embedding, and the actual outside
boundary chart proves `isOpenEmbedding_actualOutsideLocalMap`.
The exact base and normal formulas and actual quotient value are recorded.

For every interior time, `center_mem_outsideDomain` proves that this
actual three-dimensional chart contains the prescribed central point.
Actual strict outside-base membership follows from the proved uniform
strip theorem at u=0, and the angular offset vanishes there.

## Endpoint distinction and scope

The planar inverse chart includes both endpoint times because gamma is
defined on the whole real parameter plane and its actual derivative is
invertible there. The actual outside boundary three-chart contains a
prescribed central point only for `0<t<1`. At a port endpoint the base
lies on a hole circle and is excluded from the strict outside chart.
The source respects this distinction; it does not claim a port-crossing
boundary chart from the outside chart alone.

These results are pointwise local open embeddings on produced open
neighborhoods. They do not by themselves give a single uniform injective
strip around the whole center arc, identify its two port transitions,
assemble a periodic solid torus, or determine an attaching framing.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- Eight meaningful public endpoint axiom queries: exit 0; only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Frozen target and three actual analytic/chart dependencies have
  matching before/after hashes. No Lean source was modified.

Evidence: `research/boundary_periodic_outside_inverse_semantic/`.

Queried endpoints: `planarDerivative_first`, `planarDerivative_second`,
`bijective_planarDerivative`, `exists_planar_openEmbedding`, `phaseShear`,
`isOpenEmbedding_actualOutsideLocalMap`, `center_mem_outsideDomain`, and
`actualOutsideLocalMap_val`.
