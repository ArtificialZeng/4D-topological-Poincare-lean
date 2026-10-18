# Actual attaching-edge neighborhoods

These seven research modules construct genuine open neighborhoods of every
attaching-edge point of `ActualPlumbingAttachment.Next`. They do not modify
the frozen main formalization, the reference tree, or the proved abstract
edge models.

## Final contract

In namespace `Poincare4D.ActualAttachmentEdge`:

```
edgeNeighborhoodHomeomorph pn cn c d :
  modelDomain pn c d ≃ₜ actualNeighborhood pn cn c d

isOpen_modelDomain pn c d : IsOpen (modelDomain pn c d)
isOpen_actualNeighborhood pn cn c d :
  IsOpen (actualNeighborhood pn cn c d)
```

`modelDomain` is an actual subset of the already proved `EdgeFour` quotient.
`actualNeighborhood` is an actual subset of the ordinary plumbing attachment.
Both sets are defined as ranges of constructed maps, whose open embeddings
are proved. They are not supplied as chart or saturation data.

`edgeChart` is the homeomorphism followed by the actual-neighborhood subtype
inclusion. `isOpenEmbedding_edgeChart` proves its actual open embedding.
For every actual marking `a : OuterTorus` with `‖a.normal‖ = normalRadius`,
`exists_edgeChart_at_edge` constructs phase centers `c,d` and a point of this
open model domain mapping to

```
ActualPlumbingAttachment.childInclusion pn cn (outerMark cn a).
```

There is no additional tube-margin, chart, coverage, framing, or manifold
hypothesis in that theorem.

## Construction and the exact matching

`ActualCollarCoordinates.lean` proves open embeddings on both actual pieces.
The child is its old radial collar with time restricted to `Ico 0 1`; its
range is exactly the already proved open `outerNeighborhood`. The parent
uses the **larger original** `BoundaryPeriodicTube.interiorTube`, restricted
to the open inverse image of `Side`, then the genuine whole Side inward
collar. Thus its domain has actual transverse room past the protected tube
radius. The protected whole marking lies in this open parent domain because
`BoundaryProtectedTube.radius_lt` and the proved collar avoidance hold.
No stronger avoidance property of the entire larger tube is asserted.

`OpenAdjunctionCoordinates.lean` and `ActualCollarAdjunction.lean` first
construct an open neighborhood of the **whole** attaching solid torus as a
true ordinary adjunction of those collar coordinates. The complete quotient
preimage, pointwise seam equality, and actual inverse are proved.

`SignedPolarCoordinates.lean` gives the actual parent signed radial formula

```
normal = (δ/r) • ((r-x) • phase(d+v)),
base circle = circleCoordinate(3 • phase(c+u)).
```

Here `x < r`, so radius is positive, but `x` may be negative. Its actual
open source retains both the larger-tube ball condition and the Side
condition. The coordinate map is proved open by actual polar homeomorphisms,
short-angle open embeddings, the original tube, and the inward collar.

The child's existing `OuterCornerSource` has coordinates

```
base = (3-y) • phase(c+u),   normal = (r-x) • phase(d+v),
0 ≤ y < 1,                 0 ≤ x < r/2.
```

Its attaching face is exactly `y=0`. The parent source is further restricted
to `x<r/2` and uses inward time `t`. The shared parameter type `PolarTrace`
records `(u,x,v)` with `0≤x<r/2`. The two trace maps are `cornerTrace`
and `smallParentTrace`, the latter at actual time zero.

`ActualPolarTrace.lean` proves that these are the **complete** attaching
traces of the two actual charts. On the child, equality to `outerMark`
forces `3=3-y`, hence `y=0`. On the parent, actual collar injectivity first
forces `t=0`. The closed-disk bound on the original marking and positive
scale `δ/r` then force `x≥0`. Both proofs return the shared parameter and
the exact source-coordinate identity, including all transverse parameters.

`PolarModelCoordinates.lean` maps those same actual source types openly into
the two pieces of `EdgeFour`. The child normal slice is `(x,y)`; the parent
normal slice is `(x,t)`. The two short angles are the unchanged real
tangential coordinates. Both complete model-side trace liftings are proved.
The actual parent ball/Side restrictions remain in this model-domain map.

Finally `ActualEdgeNeighborhood.lean` applies the independently owned
`RestrictedAdjunctionCoordinates` theorem twice: once to the original actual
attachment, once to `EdgeFour`. All of that theorem's trace assumptions are
discharged by the geometric proofs above. Composing the two actual range
homeomorphisms supplies the asserted neighborhood comparison and its inverse.
`preimage_actual_image` proves the complete preimage in **both** original
summands for every coordinate subset, not just for the whole range.

## Scope and remaining work

This completes the comparison of actual solid-torus **edge** neighborhoods
with open local domains of the proved four-dimensional edge model. Composing
with the proved `EdgeFour ≃ₜ EuclideanHalfSpace 4` supplies the corresponding
standard half-space chart; it requires no new geometric premise.

This batch does not assemble a whole atlas on `Next`. Interior points of
the attaching disk, including its normal-disk center, need the actual
two-half-line seam comparison; points away from the attaching locus need
transport of the already constructed charts through open quotient branches.
The complete finite actual tower still needs the stated open last-child
neighborhood invariant and the resulting atlas induction. No smooth
structure, required zero framing, infinite Casson-handle theorem, or final
Poincaré theorem is claimed.

## Verification

Run `python3 verify.py` from any directory. It compiles all seven sources
against official Lean 4.35.0, writes every explicit public declaration's
`#print axioms` query, and compares the hashes of recursively resolved source
dependencies before and after the check. Results are recorded in
`evidence/verification.json`, with individual build logs, the complete axiom
log, declarations, and hash manifests. Only `propext`, `Classical.choice`,
and `Quot.sound` are accepted; zero diagnostics and no `sorryAx` are required.
