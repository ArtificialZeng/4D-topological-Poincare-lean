# Actual Whitehead PL compression cut bridge

The proof packet uses the actual compression theorem at `ae9a70dac8`
and the actual disk-core theorem at `c7f6d2d70a`.

- `parentDisk_read` identifies the given radius-one exterior disk
  pointwise with its radius-two parametrization in the same parent.
  `markedTrace_read` preserves the original marked loop pointwise.
- `actualOuterCompression_essentialBoundary` takes the winding witness
  from `IsActualOuterCompression` and reads it on this disk's
  `BoundaryBicollar` boundary map. A trivial image of the based loop
  would null-homotope the original marked loop and kill the retained
  nonzero meridian winding.
- `actualOuterCompression_bicollar_contradiction` uses the disk-core
  theorem on that very bicollar. The intersection point is in the
  original signed child, contradicting the given compression certificate.
- `footprint_PL_rim` produces a PL parametrization of the certified
  disk footprint and proves that its simplex boundary image equals
  the footprint's intersection with the original total PL boundary.
  The proof compares the two exact disk parametrizations using
  invariance of domain on their interiors. The footprint's entire
  boundary trace lies in the original marked outer component.
- `actualBoundaryBicollar_of_relativeClosedPLPrism` takes a centered
  finite PL prism over the exact footprint, with its sidewall boundary
  equation and its neighborhood condition at the central slice.
  It shrinks the time coordinate uniformly so that its image is open
  in the original parent and lies outside the entire closed child.
  The constructed bicollar has the original disk on its central slice
  and the exact outer boundary product test.
- The exact original exterior and physical adjacent-shell injectivity
  statements are available with separate supplier premises. The shell
  result consumes the established compression theorem for the same
  outer mark and the same two unary stages.

## Remaining relative PL supplier

The remaining geometric goal is `CompressionBicollarSupplier b T`.
`CompressionPrismSupplier b T` supplies a sufficient relative PL prism
for each exact disk.

The general PL route first needs a subdivision of the given finite
complex carrying the exact disk footprint and its planar comparison.
The free-triangle induction in `SurfaceSplitDiskNeighborhood` then
provides the PL three-ball derived neighborhood. A relative link
comparison must identify its intrinsic boundary with the original
boundary near the disk. The splitting and gluing construction in
`SurfaceSplitPrismChart`, followed by the intrinsic boundary formula
in `PrismBoundary`, must supply the centered PL prism and the lateral
boundary equation on a band about its center.

The pinned import probe for `SurfaceSplitDiskNeighborhood` failed
for a missing object. A static import scan with available objects as
leaves counted 51 missing modules for that producer and 362 for
`SurfaceSplitPrismChart`. The `InteriorDiskCollar` route has 378
missing modules and its exposed properly embedded disk theorem takes
a PL three-ball of ambient rank three and supplies a one-sided collar.
`BicollarEmbedding` concerns closed polyhedral surfaces and has 125
missing modules in this environment. These reference routes leave
the relative prism for the arbitrary triangulation as the open step.

## Verification

All seven official modules passed Lean 4.35.0 under the original
240-second, 8 GiB and 8,000,000-heartbeat limits. The maximum wall
time was 25.78 seconds and the maximum resident memory was
4.78 GiB. The audit checked 113 owned declarations, 89,571
transitive declarations, six exact types, and the public disk-core
consumer call. The only axioms are `propext`, `Classical.choice` and
`Quot.sound`. Thirteen imported source and object pairs match the
accepted disk-core and compression receipts. Independent acceptance
of this packet is pending.
