# Round three: attached-side surgery checked; full pair open

**The actual full setwise attaching-solid-torus pair is still unproved.**
There is no boundary unknotting homeomorphism, no inverse to such a map, no
invariant obstruction to the pair, and no zero-framing or corrective-tube
claim in this checkpoint. The corrected pointwise marking extension also
remains unproved. Arbitrary geometric Casson relative standardness and the
four-dimensional Poincare theorem are not consequences of this work.

## Exact consumer retained throughout

For every `sign : Fin 1 -> Bool`, on the SAME
`FiniteSingleCancellation.Filled sign`, find a homeomorphism to

```text
closedBall (0 : Complex) (FiniteKinkPorts.outerRadius 1) x
closedBall (0 : Complex) GlobalSelfPlumbing.normalRadius
```

that takes the entire range of

```text
a |-> CoreFramedTubeBridge.parentInclusion sign
        FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
        (FiniteCorrectedOuterMark.correctedMark sign a)
```

onto the entire standard outer solid torus. The full closed normal disk and
its boundary circle are part of this target. The older chosen-tube
`CoreCassonTarget.FilledParent` has not been substituted for this quotient.
Freedman printed p.394 footnote 8 characterizes zero framing by the setwise
ball pair. It does not justify demanding the corrected pointwise mark first.

## Actual checked maps

`ActualSurgeryBoundary.lean` constructs the free boundary of the ACTUAL child
as a continuous map

```text
replacement : Disk x sphere(0,tubeRadius sign) -> Filled sign.
```

It uses the existing whole-child comparison `filledToSingle` and the actual
adjunction cell, not a new cancellation assumption. Under the existing
unmarked cancellation, its coordinates are exactly `(diskShift z,w)` for
every closed disk point and every transverse circle point. Consequently the
whole replacement is embedded and lies on the sphere of the known ball
chart `sphereCoordinates`. It is disjoint from the ENTIRE corrected retained
outer solid torus; the proof uses the actual quotient fiber relation and
the existing full-tube avoidance of the retained outer collar.

`replacement_gluing` proves, for EVERY longitude `theta` and EVERY transverse
circle point `w`, the equality

```text
replacement (diskBoundary (phaseCoordinate theta),w)
  = parentInclusion (ExplicitFiniteGeneratorTubes.tube sign 0 (theta,w)).
```

Thus the transverse parameter on the full surgery-edge torus is preserved
literally. This is an actual gluing equation; it does NOT by itself calculate
the zero-framing integer relative to the retained torus.

The maps `cap sign false` and `cap sign true` are the entire child disks at
the actual transverse-circle points `-r,+r`. They are embedded, mutually
disjoint, lie in the actual filled sphere, and their full boundary equations
are exactly the corresponding two original tube longitudes. Choosing smaller
interior normal points would not give boundary compression caps and was not
done. The cap statements actually call the replacement construction and its
proved equations; no separate cap-model library was introduced.

These are prerequisites for a compression of a global parent page. They are
not a completed compression of that page or proof of the full pair.

## Attempted construction and remaining geometric step

`CONSTRUCTION.md` fixes the attempted construction. `PAGE_ATTEMPT.md` records
its concrete normal-phase prescriptions and a precise possible supported
radius-change map with inverse. The attempted page is a normal graph on the
outside pair of pants, glued to the local Hopf-annulus page and an outer
radial annulus. Its intersection with the actual tube must be exactly the
FULL real-diameter annulus. Compressing that annulus would use the checked
caps, then a normal neighborhood and a sphere homeomorphism would have to
normalize the full original attaching solid torus.

No such global page has been constructed here. A specific unresolved point
is that the existing three-dimensional tube embedding does not imply that
its base projection is an embedded planar strip over the whole chosen
radius. The available planar inverse charts and injective core give a
sufficiently narrow strip, without identifying that width with the actual
chosen radius. A supported radial change in the actual open protected tube
is a possible construction; its descent on the actual filled sphere and
preservation of the full retained torus remain unproved. It was not silently
used as an equivalence of models.

After that issue there are still the global page's embeddedness and
two-sidedness, its exact full-tube intersection, the compressed disk's local
flatness, and an ambient normal-neighborhood/unknotting map for the complete
retained solid torus. A core-circle computation would not remove these
obligations. This is a failure to finish the selected positive construction,
not a proved obstruction to the candidate pair. No further negative
coordinate ansatz or claimed framing correction was produced.

## Compilation, axioms, and provenance

From the assigned worker directory:

```sh
python3 round3/compile.py ActualSurgeryBoundary.lean
python3 round3/compile.py AxiomAudit.lean
```

The wrapper reads `round3/environment.json`, sets its own `LEAN_PATH`, and
runs the absolute official
`toolchains/lean-4.35.0-darwin_aarch64/bin/lean` with `--root` and all object
outputs inside `round3`. Observed version is Lean 4.35.0,
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; the reused pinned Mathlib checkout
is `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The ENTIRE final source compiled with exit code 0 and empty diagnostics.
Every public declaration was queried by the compiled `AxiomAudit.lean`;
each has only `propext`, `Classical.choice`, and `Quot.sound`. Exact commands,
diagnostics, source hashes and complete axiom output are in
`evidence/verification.json`. Final source SHA256:
`69916e4e16899a8f34b4de38e75b1f43a0ea1cc34e5d7230fec654f97f84cd6b`.
Audit SHA256:
`475f418b536f35596fc1b8bb582082a63e05598260656fe53df96e0c6e806e43`.

`evidence/imported-caches.tsv` and `evidence/cache-reuse.json` identify every
reused `.olean` path and hash the research dependencies. Specifically the old
research objects reused were ReferenceCancellation, SingleKinkCancellation,
FiniteSingleCancellation, StandardCutTriangularCoordinates, TriangularBody,
TriangularBodyBall, CoreCutNormalization, SliceFoldComparison,
CoreExplicitCancellation, ExplicitCorrectedAttachment, FiniteSingleRadial,
FiniteSingleGlobal, OuterCutBands, Round2ActualOuterLift and
Round2ActualRoofTori. Toolchain, package, differential-geometry and canonical
formal objects were reused at the recorded paths, not recursively rebuilt.
No old object was overwritten.

`prior-freeze.json` records prior static hashes and `evidence/closeout.json`
checks them again. All compared earlier source/object/evidence hashes are
unchanged. Failed elaborations and their exact source snapshots, logs and
commands remain in `evidence`; they were routine elaboration failures, not
mathematical counterexamples. `FREEZE.json` freezes this round's final local
artifacts. All writes in this round stayed under `round3/`; no child agent,
new worker, global change, commit or submission was made.
