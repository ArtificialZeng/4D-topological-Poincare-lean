# Actual global compact self-plumbing: verified scope

The source is `formal435/Poincare4D/GlobalSelfPlumbing.lean`, namespace
`Poincare4D.GlobalSelfPlumbing`. It imports the frozen signed local plumbing
primitive, without changing that file. The new construction is an actual
adjunction quotient; no Hausdorff, manifold, engulfing, Euclidean-interior,
normal-form, or framing conclusion is supplied as a structure field.

## Actual pieces and gluing

In `Plane = ℂ`, let `R = 1/4`, `r = 1/8`, and

```text
P = closedBall(0,3) \ (ball(+1,R) ∪ ball(-1,R)),
Outside = P × closedBall(0,r),
Torus = sphere(0,R) × closedBall(0,r),
Ports = Bool × Torus.
```

This is the literal planar disk with two holes, rather than an abstract
outside component with two maps postulated to exist. The two port maps are
`(z,w) ↦ (+1+z,w)` and `(z,w) ↦ (-1+z,w)`. The theorem
`innerPort_mem_outsideBase` proves their values belong to the specified
outside region. The two maps together are a closed embedding:
`isClosedEmbedding_outsidePorts`. Separation uses the actual center
distance `2 > 2R`.

`LocalPatch negative` is the previously constructed `ClosedPlumbing` at
these radii. Its left outer torus is the existing first-piece marking. The
new `rightOuter` is the actual second-piece marking. Its physical
realization is `signedSwap negative (z,w)`, not a sign label attached to an
unchanged map. Both maps are closed embeddings and their images are
disjoint. They combine into `isClosedEmbedding_localPorts`.

`Space negative = AdjunctionSpace (localPorts negative) outsidePorts` uses
the upstream quotient topology. The compact closed-embedding gluing
theorem proves `T2Space (Space negative)` from the actual maps, and
compactness follows from the continuous surjection from the compact sum
of the pieces. Both canonical inclusions are closed embeddings. The
theorem `innerPort_coherence` states the actual seam identifications.
In particular the two local branches are attached to two holes of the
same specified outside region, rather than remaining two separate patches.

## Retained outer marking

The actual map

```text
outerMark : sphere(0,3) × closedBall(0,r) → Space negative
```

comes from the original outer circle in `P`. It is a closed embedding,
its image is compact and closed, and `markingHomeomorph` parameterizes
that image. The image is disjoint from the entire local-patch image,
which is stronger than disjointness from just the two seams. The proof
uses `3 > 1+R` and the actual adjunction collision criterion.

## Source interpretation and remaining work

Freedman's self-plumbing description, printed p. 375, starts with a
single disk bundle and interchanges base and fiber at two small base
disks. Cutting that disk into this literal two-hole region and its two
closed filling disks gives the finite cut-and-glue geometry implemented
here. The local transition is the explicit signed coordinate interchange
already verified in `KinkyPlumbing.lean`. Thus this is a concrete global
compact self-plumbing candidate with its actual retained outer product
marking. The source interpretation is a geometric reading, not a Lean
theorem identifying this model with every convention for a kinky handle.

The following are **not yet proved** in this file:

- A formal path-connectedness theorem for the literal region `P`.
- A four-manifold-with-corners atlas, rounded boundary, or seam collar.
- A global immersed core disk parameterization, and its comparison with
  the separate explicit Whitney-disk model or `ActualKinkLoop`.
- Identification of the retained marking with the source's globally
  zero-framed attaching region.
- A diffeomorphism to `S¹ × D³`, a generator theorem for its fundamental
  group, a complete kinky-handle pair, or a Casson tower/handle theorem.

In particular compactness and Hausdorffness do not stand in for any of
these missing assertions. The model is not used here to infer a relative
pair theorem or a Euclidean interior.

## Verification

`lake build Poincare4D.GlobalSelfPlumbing` completed successfully with
2516 jobs and zero warnings on Lean 4.35.0-rc3. `AxiomAudit.lean` separately
checks all 52 public named declarations and all five source instances.
Its output uses only `propext`, `Classical.choice`, and `Quot.sound`, with
no `sorryAx`. The source hash and exact check metadata are in
`verification.json`; raw evidence is in `build.log` and `axioms.log`.
