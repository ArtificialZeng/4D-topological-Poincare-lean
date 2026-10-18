# Independent audit: BoundaryTubeMarking

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryTubeMarking.lean`.
SHA-256: `5a58d0f0740f7ca22d06defdc9de602b686954825674bf5106ac3bcce8815771`.

## Actual complete solid-torus marking

`boundaryMark` composes the actual whole-solid-torus coordinate
homeomorphism with the actual protected periodic tube. Its domain is the
child's complete radius-three sphere times the radius-r normal closed
disk. The target is the actual boundary space, and the complete normal
disk is retained rather than collapsed to the core.

`isClosedEmbedding_boundaryMark` follows by composing the genuine
coordinate homeomorphism with the proved protected tube closed embedding.
The actual boundary set is closed in the actual parent space, so its
subtype inclusion is closedly embedded. `isClosedEmbedding_attachMap`
therefore proves a genuine full attaching-region closed embedding into
the whole actual parent space. The continuous-map wrapper has the exact
same point values; it adds no geometric data or hypotheses.

## Exact central generator

`attachMap_core` first uses the actual full coordinate homeomorphism's
zero-normal formula. It then uses the actual protected tube's exact
center identity with the original periodic family's core circle. After
inclusion in the actual parent space this is definitionally the already
proved `BoundaryPeriodicGenerator.spaceCircle` at `circleCoordinate z`.

This is pointwise equality on the whole central circle, not merely a
statement that the image represents a generator up to homotopy. The
generator property itself comes from the independently proved actual
periodic-core homotopy equivalence and is not an input field of the mark.

## Separation from the complete retained collar

The actual protected tube theorem separates its entire actual
space-valued range from the entire compact old collar range. The mark
is a composition with a genuine whole-domain homeomorphism, so
`attachMap_avoids_collar` applies that theorem to every actual marked
solid-torus point, retaining every normal coordinate.

`disjoint_attachMap_collar` records the resulting full range separation.
It is stronger than central-circle separation or separation merely from
the old outer face. `attachMap_ne_outerMark` follows because every point
of the old actual outer marking is the time-zero point of that actual
collar. The equality orientations in this last range argument are
correct.

The audit also read the relevant protected-tube construction: its core
separation uses actual local-block/collar disjointness and the strict
outside-core norm bound below 2 versus collar-base norm at least 2.
Continuity of the actual previous tube and a compact tube lemma then
produce a smaller positive closed-disk radius avoiding the whole collar.
Thus the marking consumes a proved actual protected tube rather than
assuming separation of a proposed attaching map.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- Eight meaningful public axiom queries: exit 0; only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Target and three actual coordinate/protection/boundary dependencies
  have unchanged before/after hashes. No Lean source was modified.

Evidence: `research/boundary_tube_marking_semantic/`.

Queried endpoints: `boundaryMark`, `isClosedEmbedding_boundaryMark`,
`isClosedEmbedding_attachMap`, `attachMapContinuous`, `attachMap_core`,
`attachMap_avoids_collar`, `disjoint_attachMap_collar`, and
`attachMap_ne_outerMark`.

## Scope

This constructs an actual closed solid-torus attaching mark whose exact
center is the actual parent generator and whose whole image avoids the
complete retained outer collar. It does not identify a prescribed zero
framing, prove manifoldhood of a subsequent adjunction, or classify an
attaching handle pair. These remaining geometric conditions are not
introduced as structure fields or silently inferred from the central
generator identity.
