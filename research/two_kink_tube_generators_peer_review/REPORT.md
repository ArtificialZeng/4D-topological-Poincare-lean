# Independent review: actual tube centers and positive canonical circles

**Result: PASS.** Reviewer: geometry_replacement, independent of the four
sources' author. No author, canonical or reference source was edited.

The reviewed frozen sources are `LocalArcProjection`, `CoreGraphCollapse`,
`OutsideArcProjection` and `TubeGeneratorHomotopy`, with the four exact
SHA256 entries in `evidence/freeze-input.json` and `verification.json`.

## Actual objects and scope

The `coreCircle` used in the endpoint is the centre of the actual constructed
`TwoKinkGeneratorTubes.tube`: the circle is composed with the real zero
normal-disk section. The imported `coreCircle_oldCoordinates` identifies
this actual centre with the original periodic family through the genuine
common-coordinate inverse. `TubeCoreCoordinates` supplies exact two-half
formulas, including its midpoint seam, and includes the necessary signed
local-port swap. The audited proof does not substitute an abstract circle
or a decorated product for that actual tube centre.

The terminal statement is precisely a free homotopy of continuous maps
from `loopCircle` into the actual whole two-kink quotient. A separate endpoint
is a homotopy wholly inside its literal actual core image. Neither is a
based fundamental-group equality at the original physical tube basepoint.

## Local arc and all signs

`LocalArcProjection` calculates the actual zero-transverse coordinates. In
the positive case both phases are π/2. In the negative case the existing
shear formulas cover all real longitudinal parameters by three non-strict
pieces, including both joins. The first and last pieces have phases π/2
and 3π/2, respectively. In the middle piece both radii equal r, so both
radial coefficients of the actual axes retraction are exactly zero.
Thus both surviving coordinate real parts vanish throughout every piece.

The local-port swap is the actual signed physical exchange. The retraction
commutes with it. Identity and conjugation both preserve zero real part,
so the argument holds for arbitrary independent choices of both signs.
The exact time-one local homotopy is used, not an assumed core projection.

`CoreGraphCollapse` uses the genuine descended homotopy of the actual core
onto its clamped real-axis graph. For a local axis point with zero real
part, the actual source-hole coordinate has exactly its own centre's real
part. The clamp fixes each of the four centres, including the two extreme
ones. The already proved centre identification closes the pair of the
specified kink; it does not identify different kinks. Consequently the
entire local first half collapses to the correct double point.

## Returned outside arc and positive direction

`OutsideArcProjection` computes the actual outside time-one projection as
an actual source-disk point with normal coordinate zero. Its shifted real
coordinate is

```
groupCenter k + squeeze(1 - 2*smoothstep(1-t)).
```

The bound on `squeeze` is proved from all three explicit pieces. It keeps
the clamp inactive on the whole returned outside arc, including all four
extreme source centres. The projected point is exactly the canonical
increasing-real connector evaluated at

```
α(t) = 1/2 + squeeze(1 - 2*smoothstep(1-t)).
```

The code constructs `α : C(I,I)` and computes α(0)=0 and α(1)=1. These
endpoint formulas certify the positive comparison. In particular, the old
`false = +1` convention is not confused with the new pair order: the
outside half is returned with time `1-t`, and the signed local-port swap
is already present in the actual coordinate formula.

## Genuine homotopies and endpoint checks

`TubeGeneratorHomotopy` constructs the connector loop inside the literal
core and proves its inclusion pointwise equal to the existing canonical
`circleMap`. Quotient surjectivity on I verifies the collapsed circle on
both halves, with midpoint and endpoints included. It is exactly a
stationary first half followed by the canonical loop reparameterized by α.

The actual graph homotopy supplies the first homotopy in the core.
`Path.Homotopic.refl_trans` removes the stationary half. Mathlib's explicit
endpoint-preserving `Path.Homotopy.reparam`, used in the correct reverse
direction, removes α; strict monotonicity is unnecessary. The reference
`pathToCircle_homotopic` converts these based path homotopies to free circle
homotopies. Finally the original actual whole-space core homotopy joins
the unprojected tube centre to its projection. All directions and
composition endpoints match the terminal positive canonical-circle map.

No homotopy, degree, generation, framing or desired geometric conclusion
is an input. The result does not establish preferred framing, a based free
basis at an untransported basepoint, arbitrary finite branching, Casson
standardness, or the final Poincaré homeomorphism.

## Independent official gate

`verify.py` fresh-checked all four entire sources with official Lean 4.35.0,
commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, into the new peer-only
`objects/` directory. Its path precedes the author directory, so all three
internal imports used the newly checked independent objects. All four
source logs are empty, with exit zero and no warnings.

All 37 explicit public declarations were independently enumerated and
queried in `evidence/AxiomAudit.lean`; only `propext`, `Classical.choice` and
`Quot.sound` occur. Forbidden tokens in the four proof sources: zero.
The complete actual import-header closure was independently resolved,
including official toolchain sources: all 5,067 source hashes match the
author's frozen closure and remain unchanged before/after the gate. The
four-source freeze manifest also remains unchanged. No unresolved import
is omitted. Detailed commands, environment, logs and hashes are retained
in `evidence/`; machine results are in `verification.json` and the identical
`evidence/verification.json`.
