# Independent audit of the actual outside boundary flowbox

**Result: pass within the stated scope.** I read the complete frozen `BoundaryOutsideFlowbox.lean`, including its embedding, range reconstruction, strict outside-path margin, coordinate inverses, core formulas, and compact tube argument. I found no substantive defect and made no source edit.

The reviewed source SHA256 is `015ece063b5ae0f3c616bd2cf2b28b23a870ad0d5b38c2d854724e476cf83622`.

## Actual piece and whole-quotient topology

`baseSet` is the actual open planar set with norm strictly below three and distance strictly greater than `portRadius` from both hole centers. `baseLift` uses those inequalities to construct membership in the existing outside base, rather than substituting a new ambient piece.

The source is the product of this actual planar set and the sphere of the actual normal radius. `outsideLift` includes this sphere in the existing closed normal disk. Its embedding is proved by reconstructing its two ambient complex coordinates; the physical product of subtype inclusions is an embedding, and the actual outside-coordinate map supplies the continuous composition needed by `IsEmbedding.of_comp`.

The window `outsideWindow` imposes only the open base condition on the whole outside piece, leaving its entire closed normal disk available. It is therefore open in that piece even at the normal boundary circle. At either actual marked port, the distance from the corresponding hole center is exactly `portRadius`, so the strict window inequality fails for **every** base angle and every allowed normal coordinate.

`isOpen_window_image` invokes the previously proved generic full-preimage theorem for an outside subset missing all actual ports. Thus its preimage under the **whole global quotient map** is exactly `Sum.inr '' outsideWindow`; there is no local-summand contribution. This gives an open image in the existing global quotient topology. The independent audit file reconstructs this exact full-preimage equality for this concrete window, in addition to checking the open-image theorem's axioms.

## Boundary membership and exact range

Every actual source value has normal norm exactly `normalRadius`, and hence fails the strict normal condition of `outsideGood`. The map consequently lands in the shared actual boundary complement. Restricting the codomain to that boundary preserves the proved embedding.

For the reverse inclusion in `range_boundaryChart`, a boundary point represented in `outsideWindow` is first transferred to the actual outside-boundary predicate using the exact boundary membership theorem. Its existing normal disk gives norm at most the radius. A strict inequality would combine with the window's base norm strictly below three to give `outsideGood`, contradicting that boundary predicate. Thus the normal norm is exactly the radius, and the actual sphere source reconstructs the original outside point coordinate by coordinate.

This proves the **equality** between the chart range and the boundary-subtype preimage of the already proved open window image. The relative image is therefore open in the whole boundary subspace. No boundary atlas, tubular neighborhood, normal bundle, or smooth structure is assumed to obtain `isOpenEmbedding_boundaryChart`.

## Actual Cartesian and angular coordinates

`baseCoordinates` is the displayed affine homeomorphism

```text
(t,u) ↦ (1-2t) + i(portRadius+u),
z ↦ ((1-re z)/2, im z-portRadius).
```

Both inverse identities and both continuous directions are proved. The first coordinate remains the existing outside-path time; it is not an unspecified arc parameter.

`cartesianSource` is the actual open subset of `(ℝ×ℝ)×ℝ` where this base lies in `baseSet` and the angular variable lies in `(-π,π)`. Its source homeomorphism only splits/recombines the two actual subtype conditions. The actual base homeomorphism is restricted to `baseSet`, and the actual `radiusWindow normalRadius ... (π/2)` supplies the normal-circle coordinate. Their product and the source homeomorphism prove that `flowboxSource` is an open embedding. Composition with the preceding actual boundary embedding proves `isOpenEmbedding_flowbox`.

`flowbox_coordinates` is an exact physical formula, not a homotopy assertion. The zero angular coordinate has actual normal value `i*normalRadius` by the shared proved phase formula. The zero transverse base coordinate has the literal existing `outsideBasePath` value. The endpoint-free source lift and subtype equalities therefore prove `flowbox_core` pointwise for every original time strictly between zero and one, with either plumbing sign.

## Strict middle-arc margins and uniform transverse rectangle

The strict hole-distance argument is substantive: for a time in `(0,1)`, subtracting the `+1` or `-1` center gives a complex number with imaginary part exactly `portRadius` and a nonzero real part. `Complex.abs_im_lt_norm` then proves the distance is **strictly** greater than the port radius. The existing bound `norm≤1+portRadius<3` supplies the strict outer margin.

For a compact middle interval `Icc a b` with `0<a` and `b<1`, every zero transverse point belongs to the actual Cartesian source. Reassociation gives an open set in `ℝ×(ℝ×ℝ)` containing `Icc a b×{0}`. `generalized_tube_lemma`, using compactness of the interval and singleton, gives a product neighborhood. An actual positive-radius ball inside its transverse open factor then gives the claimed common rectangle because the norm on the real pair is the maximum of the two absolute values.

There is no hidden assertion that the whole endpoint-containing outside path admits such a strip: both endpoints are excluded in the strict margin theorem, the source lift, and the core formula. The uniform theorem is also mathematically valid when `a>b`, in which case its interval conclusion is vacuous; a nonempty middle segment is obtained by additionally choosing `a≤b` at a consumer. This is not a defect or an extra needed hypothesis for the theorem as stated.

## Independent verification and limits

The frozen source was independently passed directly through Lean 4.35.0-rc3, exiting zero with empty diagnostics and no warnings. Seven key declarations were independently queried for axioms: the whole-quotient window openness, exact boundary range, actual boundary open embedding, Cartesian homeomorphism, actual flowbox open embedding, exact core formula, and uniform strip theorem. Only `propext`, `Classical.choice`, and `Quot.sound` occur; no `sorryAx` or additional axiom occurs. The concrete whole-quotient preimage example also elaborates successfully. Hashes of the reviewed source and six relevant geometric dependencies were unchanged before and after both checks.

Evidence is in `research/boundary_outside_flowbox_semantic/`: `KernelAudit.lean`, `kernel.log/json`, and `axioms.log/json`. These are fresh independent checks, separate from the author's build and full-public audit.

The result is an actual open three-real-coordinate flowbox of the existing boundary topology, covering the interior of the original outside segment, with a uniform transverse rectangle on each compact middle subinterval. It does not establish endpoint flowboxes, agreement of different flowboxes on full transverse overlaps, periodic whole-loop disk coordinates, an attaching solid torus, or a zero-framing comparison.
