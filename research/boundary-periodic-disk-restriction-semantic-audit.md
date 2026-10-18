# Independent audit: BoundaryPeriodicDiskRestriction

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryPeriodicDiskRestriction.lean`.
SHA-256: `58f678676f38b7deffdaa968dd22b0697482cc1f03069b782c6937d9b276f179`.

## Explicit remaining geometric hypothesis

The final theorem explicitly assumes that the actual periodic family has
an actual open inverse neighborhood at every point of its central
circle. This includes both ports; the consumer does not claim to prove
that hypothesis. Actual core injectivity is supplied by the independently
proved `BoundaryPeriodicCore.injective_coreCircle`, not by another input.

Under that stated condition, the genuine compact-core open-embedding
theorem produces an open transverse neighborhood V of actual transverse
zero on which the entire actual circle product is openly embedded.

## Actual complex disk and actual inverse coordinates

`planeCoordinates` identifies the actual transverse coordinates `(u,v)`
with the actual complex plane via the inverse of the real/imaginary
continuous linear equivalence. The first coordinate lies in the actual
open width interval. Thus this map is an actual open embedding and sends
actual transverse zero to complex zero.

Restricting it to V remains openly embedded, with open complex image
containing zero. The proof chooses an actual positive-radius complex
open ball in that image and halves its radius. Its actual complex closed
ball is then contained in the image. This uses the proper metric of the
actual complex plane, not a properness instance on the open transverse
strip.

The homeomorphism from V onto its actual complex image has a genuine
continuous inverse. Restricting that inverse to the closed ball defines
the actual map d back into V. The identity `c(d(z))=z` is proved from the
homeomorphism's actual inverse identity. It both recovers disk coordinates
and identifies d(0) with actual transverse zero using the global
transverse coordinate embedding's injection.

## Actual closed embedding and actual open interior

G is the original periodic family composed with the actual map
`(circlePoint,z) -> (circlePoint,d(z))`. Its injectivity follows from
the actual uniform family restriction's injection and then from the
identity `c(d(z))=z`. Its source is the actual compact circle times an
actual complex closed ball, which is compact. The actual boundary target
is Hausdorff, so G is closedly embedded.

The center identity is exact: G at every circle point and disk zero is
the previously defined actual `coreCircle`, rather than a homotopic or
reselected circle.

For the interior, the restriction d' from the actual complex open ball
is openly embedded: composing it with c is exactly the open-ball
inclusion into the complex plane. The natural circle-product map into
the actual `univ × V` restriction is also openly embedded. Composing
these with the proved uniform family open embedding yields exactly the
stated open embedding of G on circle times the actual open ball. The
proof therefore supplies an open interior image, not merely a closed
disk-product embedding.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- All six public declarations and two relevant dependency endpoints were
  queried with `#print axioms`: exit 0; only `propext`, `Classical.choice`,
  and `Quot.sound`.
- Target and three actual extraction/core/family dependencies have
  matching before/after hashes. No Lean source or aggregate was edited.

Evidence: `research/boundary_periodic_disk_restriction_semantic/`.

The six target declarations are `planeCoordinates`,
`isOpenEmbedding_planeCoordinates`, `planeCoordinates_zero`,
`planeCoordinatesOn`, `isOpenEmbedding_planeCoordinatesOn`, and
`exists_closedDisk_restriction`. The dependency queries are
`CompactCoreTube.exists_uniform_openEmbedding` and
`BoundaryPeriodicCore.injective_coreCircle`.

## Scope

This is a valid conditional construction of an actual compact disk-product
restriction with exact actual center and open embedded interior. It does
not discharge the all-core inverse-locus hypothesis for the concrete
family. In particular it must not be described as the unconditional
actual periodic solid-torus application before both port inverse
consumers are completed. It also does not compare the resulting product
coordinates with a prescribed attaching framing or classify a handle
pair.
