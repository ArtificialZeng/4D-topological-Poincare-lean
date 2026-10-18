# Independent audit: BoundaryPeriodicSeamSource

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryPeriodicSeamSource.lean`.
SHA-256: `ac7b1dbc56e9628505d34b086fc291b0de60f3bd1caa2eaefb4f7d54e5cd8119`.

## Actual time bend and exact inverse

The actual local longitudinal length is positive. The chosen low-side
circle-time slope is `3R/(2*length)`, hence positive. `bend c hc` maps
negative real time to c times that time, and positive real time to half
that time. Its displayed inverse divides negative inputs by c and doubles
positive inputs. The min/max formulas agree at zero, and all inverse
identities and continuity are proved on the whole real line. This is a
genuine homeomorphism, not a piecewise injection whose inverse is assumed.

`seamLift` then negates the bent coordinate for the left seam, or adds
1/2 for the right seam. Its exact branches are

```
left:  -slope*tau  (tau<=0),  -tau/2      (tau>=0)
right: 1/2+slope*tau          1/2+tau/2.
```

Thus zero maps to the actual two circle seam parameters 0 and 1/2.
Both complete source transverse coordinates remain unchanged.

## Actual circle source chart and product open embedding

The circle chart is the actual quotient open partial homeomorphism on
`(centerTime-1/2,centerTime+1/2)`. At the left seam this is `(-1/2,1/2)`;
at the right it is `(0,1)`. Each includes its desired seam and excludes
the other seam class. The actual quotient map is openly embedded on this
source; no injective quotient interval containing both representatives
of one endpoint is asserted.

`realCoordinates` combines an actual product reassociation with the
global `seamLift` homeomorphism. `sourceDomain` is its explicit open
preimage of the appropriate circle-source interval and the actual family
u-width interval. The v coordinate is unrestricted and is preserved as
a real source coordinate, so no circle-exponential injectivity is used.

`unbox` openly includes the two actual subtype intervals into real
three-space. Composing it with `sourceCoordinates` equals the restriction
of `realCoordinates`. The resulting `isOpenEmbedding_sourceCoordinates`
therefore follows from actual open embeddings. Multiplying the actual
circle quotient chart by the identity on the actual transverse strip
gives `isOpenEmbedding_sourceMap`. Its range is open, with an actual
derived range homeomorphism.

`sourceMap_center` identifies the actual zero source point with
`(centerTime,zeroTransverse)`. `sourceMap_family` retains the exact
coordinate pair `(u,v)` for every actual transverse parameter.

## Compatibility with the two family time scales

For low time, `localTime` is `-3R*tau/length` at the left seam and
`1+3R*tau/length` at the right. The proved identity
`seamLift=localTime/2` matches the first-half concatenation parameter
exactly. The factor of 2 and the right endpoint offset are both retained.

For high time at the left seam, `-tau/2` has the same actual circle class
as `1-tau/2`, proved using the period-1 quotient equality. Its reversed
outside time is tau. At the right seam,
`1/2+tau/2=1-(1-tau)/2`, whose reversed outside time is `1-tau`. These are
precisely the two canonical high-side times of the port target chart.

The branch identities themselves do not assert physical-family membership
at arbitrary distant real tau. A later consumer must restrict to the
actual source and target chart domains and retain its near-port radial
and interval bounds. No such geometric obligation is silently discharged
by these source-coordinate formulas.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- Eight public endpoint axiom queries: exit 0; only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Frozen target, actual family/local sources, and actual Mathlib
  quotient-circle chart source have unchanged before/after hashes.
- No Lean source or aggregate was modified and no theory was added.

Evidence: `research/boundary_periodic_seam_source_semantic/`.

Queried endpoints: `bend`, `seamLift_low`, `seamLift_high`,
`isOpenEmbedding_sourceMap`, `sourceMap_center`,
`seamLift_low_eq_localTime`, `seamLift_high_left`, and
`seamLift_high_right`.

## Scope

This module constructs genuine source coordinates across both circle
seams and matches the exact radial/Bezier time scales. It does not by
itself prove that the periodic family composed with these source charts
equals a target port chart, nor that the family has an open inverse at
either seam. It also makes no uniform tube or prescribed framing claim.
