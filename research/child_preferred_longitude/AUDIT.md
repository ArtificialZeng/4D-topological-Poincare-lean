# Scope and next comparison

This audit concerns one self-plumbing, not arbitrary finite kink number.
The read-source provenance is recorded in `read-source-hashes.json`.
The local primary source is Freedman's *The topology of four-dimensional
manifolds*, printed pp. 376–378 and 381, in
`research/sources/freedman1982.pdf` (SHA256
`e1f8fa0954129889038b709a41e5583488e8527831351558af176b8326a713c7`).

## What the primary source requires

On printed pp. 376–377 the attaching product is selected using signed
intersections between the immersed core and a normally displaced copy.
The uncorrected self-plumbing product has twice the signed kink count.
Thus the framing is not selected merely by the name of a product coordinate.
On p. 378 this convention is used to attach zero-framed further handles.
Page 381 explains why the zero-framing condition matters for the attaching
pair and its end data.

There are two distinct comparisons: the child's outer longitude relative to
its own immersed core, and the parent's generator tube relative to the
zero-framed Kirby linking circle. A child correction integer alone does not
prove the parent comparison.

## Genuine comparison now formalized

`normalWinding_eq_iff_homotopic` proves the full classification of based loops
in the actual punctured normal disk. It uses the actual polar homeomorphism,
contractibility of the radius interval, and injectivity of the native circle
winding isomorphism. No loop homotopy is supplied as a hypothesis.

`exists_outer_boundary_homotopy_of_winding_eq` turns this classification into
the literal, everywhere nonzero homotopy on the radius-three source boundary.
This is suitable for the already proved `signedCount_eq_of_boundaryHomotopy`
interface for regular normalized fields.

`ActualPeripheralHomotopy` checks that every such nonzero outer-mark graph
avoids the whole actual immersed core, and gives a fiber-preserving homotopy
of the actual embedded peripheral curves in that complement. These are
explicit maps, rather than a chosen abstract solid-torus decoration.

The three-source author and independent gates both passed. They establish
these results only; they do not establish arbitrary ambient isotopy or a
converse classification of peripheral curves in the entire core complement.

## Shortest next consumer and genuine remaining gap

The next concrete consumer is owned by the root task: take a continuous,
bounded normal field with the existing nonzero whole-hole constant and
regular finite zeros; restrict its actual values to the outer circle; compare
the resulting based normal winding to the corrected reference; use the new
nonvanishing homotopy and `signedCount_eq_of_boundaryHomotopy` to deduce the
actual signed intersection count is zero. This does not define “preferred”
to mean that one selected graph happens to have count zero.

A full calibration of every boundary class still needs a proved relation
between the positive native circle winding and the Euclidean normal index,
or an equivalent calculation for every integer class. The existing
`CirclePowerDegree` interface calculates an induced fundamental-group map;
it does not by itself identify that integer with the real-derivative local
index sum on the disk. The inspected Hurewicz bridge includes a generator
sign choice and cannot silently supply a positive normalization.

To identify the count with Freedman's normally displaced-copy linking
convention, the source normal product charts and their actual joint push-off
must also be tied to that geometric interpretation. Existing whole-germ and
orientation-transition formulas are useful inputs, but the present batch
does not create a general relative-intersection invariant.

The current count theorem treats whole-hole-constant normalized fields.
Removing that condition needs an actual normalization argument or a count
of ordered source pairs. Distinct source intersections of immersed surfaces
can have the same image; the unique-image count cannot be extended without
checking this issue.

For finite kink number, the correction must be a genuine sum over all kinks,
with every crossing and chart accounted for. The single-kink raw correction
of signed magnitude two is not that theorem. Parent Kirby framing,
relative Casson-handle standardness, and the final original endpoint remain
separate unfinished obligations.
