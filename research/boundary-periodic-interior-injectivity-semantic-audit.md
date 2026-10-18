# Independent audit: BoundaryPeriodicInteriorInjectivity

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryPeriodicInteriorInjectivity.lean`.
SHA-256: `1e836fea444738eed51c6196a923a15419f6738b38c78c52bd562dfce72999b0`.

## Actual circle source and actual time conventions

`ArcSource` uses the actual real interval `(0,1)` times the actual family
transverse space. `arcMap` sends its first coordinate to the actual
quotient circle. Its open-embedding proof uses the actual Mathlib
`AddCircle.openPartialHomeomorphCoe`, whose definition was checked: its
source is `(a,a+p)`, its target is the circle minus the class of a, and
its forward map is the actual quotient map. For period 1 and a=0 this
gives precisely the claimed source chart, not an interval covering the
identified circle endpoints injectively.

`periodicFamily_first` reads the actual concatenated path and gives local
time `2t` for `t<=1/2`. `periodicFamily_second` retains the reversal of
the outside path and gives outside time `2-2t` for `t>1/2`. In particular,
the second time is not incorrectly taken to be `2t-1`. Both results hold
for every transverse parameter of the family.

## Full transverse agreement and source openness

The real local coordinate map is `(t,u,v) -> (2t,u,v)`. The real outside
coordinate map is `(t,u,v) -> ((2-2t,u),v)`. `flatten` is an actual open
embedding because its two subtype intervals are open. Composition with
the nonsingular real affine time maps, and the explicit product
reassociation for the outside coordinates, proves both coordinate maps
openly embedded on their actual source.

`localDomain` and `outsideDomain` are open intersections of the relevant
strict half interval with the preimage of the respective actual inverse
chart domain. Their map values are not compared only at transverse zero.
The local comparison uses the previously proved full
`localMap_eq_localFamily`. The outside comparison
`actualOutsideLocalMap_eq_family` identifies both actual outside point
coordinates. Its base equality is the actual gamma formula; its normal
angle equality checks both signs in

```
v + epsilon*u*(smoothstep(time)-1/2)
  = -epsilon*(1-2*smoothstep(time))*u/2 + v.
```

Thus both u and v, including their sign-dependent coupling, are retained.

## Genuine local open embeddings of the actual family

The earlier `injOn_*` results recover all three real coordinates by
injectivity of the already proved actual local inverse maps. The final
results are stronger than these injection statements.

`isOpenEmbedding_local_restriction` and its outside counterpart compose
the actual coordinate open embedding with the actual physical boundary
open embedding. The full function equalities above identify those
composites with the restriction of the original periodic family itself.
No local-injectivity assumption is introduced.

`exists_open_embedding_of_arc` transports this actual restriction through
the circle source chart. The image of the restricted source chart is
open in `loopCircle × Transverse`; its homeomorphism onto that open image
has the actual source chart as forward map. Composing with the inverse
therefore gives the restriction of the actual periodic family to that
actual open image, with exact pointwise equality.

Finally, for every first-half central time strictly between 0 and 1/2,
the actual normalized local time is strictly between 0 and 1, so the
proved local chart contains it. For every second-half central time
strictly between 1/2 and 1, the reversed outside time is also strictly
between 0 and 1, so the actual outside inverse domain contains it.
`exists_open_embedding_first` and `exists_open_embedding_second` thus
produce actual open inverse neighborhoods in the circle-times-transverse
source for all these points, with no extra injectivity input.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- Eight public endpoint axiom queries: exit 0; only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Frozen target and three actual family/inverse dependencies have
  matching before/after hashes. No Lean source was edited.

Evidence: `research/boundary_periodic_interior_injectivity_semantic/`.

Queried endpoints: `isOpenEmbedding_arcMap`, `periodicFamily_first`,
`periodicFamily_second`, `actualOutsideLocalMap_eq_family`,
`isOpenEmbedding_local_restriction`, `isOpenEmbedding_outside_restriction`,
`exists_open_embedding_first`, and `exists_open_embedding_second`.

## Scope

The source correctly excludes the two circle port parameters: the class
of 0, and the class of 1/2. Their actual crossing inverse neighborhoods
are not supplied by this module. It also does not assert a uniform
global transverse embedding or an attaching framing. Those remain
separate applications after every core point, including the ports, has
its actual local inverse proved.

