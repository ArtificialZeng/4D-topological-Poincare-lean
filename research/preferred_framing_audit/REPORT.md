# Current normal coordinates and the preferred-framing gap

Read-only semantic audit, 2026-10-16. No frozen Lean source, canonical object, or delivered ZIP was changed. This report is not a new kernel-certified framing result. Exact read-source SHA-256 values are in `read-source-hashes.json`.

## What is actually recorded

The project has actual topological product-disk parametrizations of embedded boundary solid tori, not merely central-circle homotopy classes. `BoundaryPeriodicFamily.lean:175` defines the jointly continuous full `(circle,u,v)` family, after proving equality of the entire transverse port faces. `BoundaryPeriodicLocal.lean:139` and `:148` compute the complete endpoint phases. `BoundaryPeriodicFamily.lean:59` supplies the outside normal phase. `BoundaryPeriodicDiskRestriction.lean:16` fixes the transverse-to-complex convention `(u,v) ↦ u+i v` via the real-product linear homeomorphism.

`KinkyPlumbing.det_crossingFrame` (`:275`) computes the actual ordered crossing-frame determinant as -1 for the negative branch and +1 otherwise. It is useful local sign data. It does not identify a global push-off intersection number or a preferred boundary longitude. `PlumbingCrossingChart.lean` explicitly keeps its polynomial and conjugation parameters independent and proves no such global comparison.

The child's raw outside marking is explicit: `FiniteKinkPorts.outerMark` and `FiniteOuterCoordinates.torusCoordinates` retain the full normal disk. The latter only rescales its radius and converts the angular coordinate. Neither map introduces or proves a preferred-longitude correction.

## A specific information loss in the chosen tube

`BoundaryPeriodicDiskRestriction.exists_closedDisk_restriction` (`:35`) constructs its witness internally from the actual periodic family and an inverse complex-coordinate chart (`:64`), but its statement retains only:

1. positive radius;
2. a continuous closed embedded solid torus;
3. equality on its center circle;
4. open embedding on the open-disk interior.

It omits the full pointwise formula relating that witness to `periodicFamily` and the fixed `(u,v)` convention. `BoundaryPeriodicTube.exists_closedDisk_tube` (`:54`) exports exactly this weaker conclusion. `radius` (`:64`) and especially `tube` (`:71`) use `Classical.choose` from it. An opaque existential proof is not an equation identifying its chosen map with the internally constructed witness.

Consequently the current public specification of the chosen tube does **not** fix its winding relative to the explicit phase coordinates. Precomposing a product tube by `(z,w) ↦ (z,z^m w)` (after the proved AddCircle/Circle and disk rescalings) preserves all four stated properties, for every integer m. Center agreement, generator homotopy equivalence, and open/closed embedding cannot distinguish these parametrizations. This is an insufficiency of the retained contract, not a failure of the existing tube or atlas theorems.

`BoundaryProtectedTube.tube` (`:128`) is a literal radial restriction of that chosen map, so shrinking does not restore the lost contract. `FiniteGeneratorTubes.oldTube` (`:70`), `coordinateLift` (`:94`), and `tube` (`:102`) preserve the chosen full parameters through actual open quotient coordinates, but begin with the same unspecified choice. Their central-circle theorems or free homotopies therefore cannot compute a framing integer for those frozen attaching maps.

## Primary-source obligation

Freedman, *The topology of four-dimensional manifolds*, JDG 17 (1982), printed pp.376–378, defines the desired outer longitude using signed intersections with a normal displacement of the actual immersed core. He warns that the naive unplumbing product identification contributes twice the signed plumbing count. The next-stage standard linking circles are attached with zero framing; printed p.381 explains its role in the proper attaching-pair/end data. Local copy: `research/sources/freedman1982.pdf`, SHA `e1f8fa0954129889038b709a41e5583488e8527831351558af176b8326a713c7`. [Primary scan, p.377](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf#page=21).

The two comparisons are separate: the child's raw outer longitude versus its immersed-disk zero longitude, and the parent's tube longitude versus the standard framed linking circle. Neither follows from a positive free homotopy of central circles. No final Poincare hypothesis should be enlarged by assuming either comparison.

## Shortest implementable next lemma

Create a new refined tube, leaving all frozen choices intact. Reuse `BoundaryPeriodicTube.core_mem_inverseLocus` and `CompactCoreTube.exists_uniform_openEmbedding` for this same actual periodic family. The latter gives an actual open transverse neighborhood V on which the whole circle product is embedded. Reuse `isOpenEmbedding_planeCoordinatesOn` to choose a positive complex disk strictly inside its image, with radius also smaller than `BoundaryPeriodicFamily.width`.

Define the new tube **as a function**, not by choosing an existential map:

`explicitTube (z,w) = periodicFamily negative (z, (⟨w.re, width bounds⟩,w.im))`.

Only its small radius is chosen. Prove joint continuity, this full formula for every closed-disk point, closed embedding, open embedded interior, center exactness, and the exact two constant-real/constant-imaginary push-off formulas. The old uniform inverse theorem proves injectivity of this literal map; complex coordinate inversion proves the disk-coordinate lift lies in V. No framing condition is an input. This repairs the contract needed before calculating a relative invariant; it still proves no preferred or zero framing.

After that lemma, define and calculate an actual peripheral/intersection invariant with the global orientations, normal displacement, seam transitions, and signed local contribution. Only a proved computation can select an integer correction. The existing reference `Topology/Manifold/ClosedSolidTorusTwist.lean` gives `closedSolidTorusTwist k`, its exact disk-rotation formula, norm preservation, and slope-action formula; it can implement a computed correction. It supplies neither the required integer nor its zero-framing interpretation.

No claim here identifies the old existentially chosen tube with the proposed refined tube up to a framing-preserving isotopy. Such an identification would itself need a theorem and cannot be obtained from their shared center circle alone.
