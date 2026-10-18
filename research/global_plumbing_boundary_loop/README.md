# A genuine embedded circle in the actual global plumbing boundary

Source: `formal435/Poincare4D/GlobalPlumbingBoundaryLoop.lean`, namespace
`Poincare4D.GlobalPlumbingBoundaryLoop`. It imports the shared
`GlobalPlumbingBoundaryDefs.BoundarySpace negative`, the actual complement
of the previously constructed intrinsic open interior, with its inherited
subspace topology. No frozen source is modified.

## Actual coordinates and endpoints

Write `R=1/4`, `r=1/8`, and `imaginary a = I*a`. `markedPort` is the
actual original solid-torus coordinate pair `(iR,ir)`; its base lies on
the radius-`R` circle and its normal on the radius-`r` circle. Each
`boundaryPort negative b` is the image of that exact marked point through
the actual local-port inclusion and global quotient inclusion.

The outside path has exact coordinates

```text
base(t) = (1−2t)+iR, normal(t)=ir,  t∈[0,1].
```

`outsideBasePath_norm` proves its base norm is at most `1+R<3`.
The imaginary part of its difference from either real center is `R`,
so `outsideBasePath_mem` proves both hole distances are at least `R`.
Its normal norm is exactly `r`; `outsideBoundaryPoint` therefore lies
in the actual outside boundary at every time. Its two endpoints are
proved to be the original two outside port points.
`outsideBoundaryPath` maps it into the actual boundary subspace, and
`innerPort_coherence` proves its endpoints equal the actual local
`boundaryPort` endpoints.

The local physical path starts at `A=(iR,ir)` and ends at
`signedSwap negative A`. Its pieces are:

- Left radial piece `A→B=(ir,ir)`, with decreasing first imaginary radius.
- For `negative=false`, a right radial piece `B→(ir,iR)`. There is no
  constant middle interval in this case.
- For `negative=true`, the genuine common phase semicircle
  `(e^(iπt)ir,e^(iπt)ir)` from `B` to `−B`, followed by the right radial
  piece `−B→(−ir,−iR)`.

`PhysicalBoundary` requires actual closed-cross membership and both
physical coordinate norms at least `r`. Every local piece has this
membership proved. The phase piece has both norms exactly `r`, and
the radial pieces keep the relevant normal norm exactly `r`. Hence
they lie outside the actual `localGood` predicate, including through
the concave-radius corner. `localBoundaryPoint` uses the proved local
realization homeomorphism to map them into the actual local boundary;
`localBoundaryMap` then uses the actual global local inclusion.
`localBoundaryMap_left` and `_right` verify the exact original port
endpoints, including the actual conjugation in the right physical
coordinate when `negative=true`.

`localBoundaryPath` and `outsideBoundaryPath` both run from the actual
left port to the actual right port. The actual closed path is

```text
boundaryLoop = localBoundaryPath.trans outsideBoundaryPath.symm,
circleLoop   = pathToCircle boundaryLoop.
```

The map is to `BoundarySpace`, so boundary membership holds at every
parameter by construction, rather than being a property postulated of
an abstract loop.

## No extra collisions

Both radial paths are injective by their strictly changing real radius.
The phase path is injective because its phase angle lies in `[0,π]`,
where the actual circle exponential is recovered by the complex argument.
The left and right radial pieces meet only at their shared endpoint in
the positive case. In the negative case, the left radial piece meets
the phase piece only at `B`, the phase piece meets the right radial only
at `−B`, and the two separated radial pieces are disjoint. The actual
`injective_trans` theorem therefore proves
`injective_localPhysicalPath`. Actual local and global inclusion
injectivity gives `injective_localBoundaryPath`.

`injective_outsideBoundaryPath` uses its strictly changing base real
coordinate. `outsideBoundaryPoint_eq_port` checks *every* actual port
index and angle: the outside segment can meet a radius-`R` gluing
circle only at its two endpoints. It uses the exact imaginary part and
the complex norm-square identity, not a picture of tangent circles.
The actual quotient collision criterion then proves
`local_outside_intersection`: the global local and reversed outside
path images meet only at their actual endpoints.

The upstream `pathToCircle_trans_injective` theorem yields
`injective_circleLoop`, and compactness of the circle with the actual
Hausdorff boundary target yields `isClosedEmbedding_circleLoop`.
Finally `boundaryLoop_eq_iff` proves the full interval fiber statement:

```text
boundaryLoop s = boundaryLoop t ↔
  s=t ∨ (s=0 ∧ t=1) ∨ (s=1 ∧ t=0).
```

This rules out additional fibers and constant subintervals. The proof
uses the actual quotient-circle injectivity and the standard interval
representative theorem, distinguishing the two closing endpoints.

## Scope and verification

This module constructs and verifies the actual embedded boundary circle.
It does not assume or prove here that it generates the global fundamental
group; that comparison requires the separate explicit circle-coordinate
argument. It supplies no nullhomotopy or generator field. It does not
construct a solid-torus neighborhood or zero framing of the circle,
establish a boundary manifold atlas, identify a framed kinky-handle pair,
or build a Casson handle.

`lake build Poincare4D.GlobalPlumbingBoundaryLoop` completed 3422 jobs
with exit 0 and zero warnings on Lean 4.35.0-rc3. All 64 public declarations
are audited by `AxiomAudit.lean`. Only `propext`, `Classical.choice`, and
`Quot.sound` occur, without `sorryAx`. `verification.json` records the
frozen source hash and exact check metadata; raw evidence is in
`build.log` and `axioms.log`.
