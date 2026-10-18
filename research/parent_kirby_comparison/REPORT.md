# Standard Kirby reference and the remaining actual-parent comparison

The new compiled result supplies an independent standard reference. It does
not prove that the current actual parent generator tube has Kirby framing
zero. The precise missing comparison is geometric and relative to the retained
outer attaching region; neither the existing homotopy equivalence nor the
child's corrected normal-section count supplies it.

## Primary-source distinction

The source is Freedman, *The topology of four-dimensional manifolds*, §2.
The local PDF is `research/sources/freedman1982.pdf` (SHA-256
`e1f8fa0954129889038b709a41e5583488e8527831351558af176b8326a713c7`).
Printed pages 377 and 378 were also inspected visually; local renderings are
`printed-377.png` and `printed-378.png`. The text below uses printed page
numbers, not PDF indices.

1. **Printed 374–375:** a framed two-handle attaching circle is drawn in the
   boundary S³ of an independent zero-handle B⁴. The framing integer is the
   linking number of its center and a normal parallel there. Dotted circles
   stand for deleting neighborhoods of standard unknotted, unlinked slice
   disks in B⁴. This is expressly used to give the integers a meaning, rather
   than declaring an intrinsic zero around each one-handle.
2. **Printed 376–377:** the child's outer attaching longitude is characterized
   by the immersed-core normal displacement having signed intersection zero.
   The inverse unplumbing product coordinate instead contributes twice the
   signed number of kinks. This is the calculation now addressed by the
   corrected normal-field and signed-count developments.
3. **Printed 377–378:** the local Hopf-picture and one-handle construction is
   redrawn as a Whitehead-link Kirby picture, preserving a distinguished
   torus and the attaching marking. The next children are attached to
   zero-framed simple linking circles to the dotted one-handles. This is the
   **parent** zero-framing reference, distinct from item 2.
4. **Printed 380–381:** the definition uses actual finite-stage inclusions;
   zero framings are essential for the stated proper homotopy type and end
   group system. Whole-stage π₁ killing by itself does not establish this
   condition. Printed 394 gives a second independent standard-ambient
   description of preferred parallels by nullhomotopy/linking zero in
   ∂(D²×D²).

The exact passages are text lines 770–795, 837–879, 889–937, and 1020–1043 in
`research/sources/freedman1982.txt`. This report does not treat diagram
isotopy as a proved Lean theorem.

## The actual standard reference now constructed

The new namespace is `Poincare4D.StandardKirbyReference`. There are no
geometric-input structures and no assumptions asserting a framing integer.
The following are actual definitions and proofs.

Let

```
S = {(z,w):ℂ×ℂ | ‖z‖²+‖w‖²=1},
C(t) = (exp(2πit),0),  D(t) = (0,exp(2πit)).
```

`sphereHomeomorph` explicitly identifies `S` with the actual unit sphere in
`EuclideanSpace ℝ (Fin 4)`, using ordered real coordinates
`(Re z, Im z, Re w, Im w)`. Thus this is not the sphere for the sup norm on
the product `ℂ×ℂ`.

For `0<r<1`, the actual solid-torus map is

```
T(t,w) = (sqrt(1-‖w‖²) * exp(2πit), w),  ‖w‖≤r.
```

`isClosedEmbedding_tube`, `tube_center`, and
`isOpenEmbedding_interiorTube` establish a genuine product neighborhood of
`C`. `tube_avoids_dottedCircle` proves that its entire closed image avoids
the other coordinate circle `D`, including the closed-disk edge.

The important independent topological endpoint is

```
complementCoordinates : (S \ range C) ≃ₜ (ball (0:ℂ) 1 × Circle),
  (z,w) ↦ (z,w/‖w‖).
```

The inverse is `(z,c) ↦ (z,sqrt(1-‖z‖²)*c)`. For **every** nonzero complex
normal value `w` in the radius-`r` disk, `pushOff_nullhomotopic` proves that
`t ↦ T(t,w)` is nullhomotopic in the actual complement `S \ range C`.
The homotopy shrinks the first disk coordinate to zero while keeping the
second phase constant, then uses the actual inverse homeomorphism. The
vanishing is not defined as the value of a chosen phase readout.

The integer calibration is also actual. `twistedPushOff_tube` identifies
the whole twisted sphere curve with the previously proved product
fiber-rotation homeomorphism. For any positive real normal `a≤r`,

```
complementWinding_twistedPushOff ... m :
  complementWinding (twistedPushOffLoop ... m ...) = m.
```

Here `complementWinding` is Mathlib's native AddCircle winding after the
actual second-coordinate polar projection. Its proof uses the real lift
`t ↦ m*t` and `AddCircle.windingNumber_eq_div`. The period-one positive
circle convention is fixed by `phaseCoordinate_real`; no uncalibrated
isomorphism ℤ≃ℤ is chosen. `complementAngle_meridian` sends the actual
other coordinate circle to the identity circle map. No theorem equating
this polar integer to a separately defined global oriented linking-number
invariant is claimed.

## What the current actual plumbing interfaces already preserve

The obsolete choice-specification issue is not the present obstruction:

- `ExplicitPeriodicTube.tube_apply` and
  `ExplicitProtectedTube.tube_apply` retain the **entire** Re/Im normal
  coordinate; only radii are chosen.
- `ExplicitFiniteGeneratorTubes.coordinateLift_re_im`
  (`stable435/formal/Poincare4D/ExplicitFiniteGeneratorTubes.lean:154`)
  transports the complete periodic family through the common open quotient.
  `FiniteCommonGeneratorBlocks.lean:22–48` gives the actual local identity
  and outside translation formulas. Thus a correctly established
  single-kink framed comparison can be transported to each finite component
  without choosing a new tube or discarding the normal parameter.
- `FiniteKinkHomotopyType.lean:14–24` is an actual **homotopy** equivalence
  and its core representative formula. It is not a marked one-handlebody
  homeomorphism.
- Current manifold and physical orientation atlases prove genuine local
  topology and overlap signs. They do not turn the parent marking into a
  dotted-unlink Kirby presentation.

In particular, the local normal parameter is not a globally constant
physical angular direction. `BoundaryPeriodicLocal.lean:79–85` distributes
the `v` displacement between the two phase coordinates using the actual
weight, while `BoundaryPeriodicFamily.lean:54–56` uses a different outside
formula. Inspecting only the outside arc, the center curve, or a positive
Jacobian does not compute the global integer relative to an independent
Kirby reference.

## Precise missing construction and the next useful lemma

A neighborhood homeomorphism obtained by composing the inverse of the
current tube with `T` is **insufficient**: that would force agreement by its
definition and would not be an independently fixed Kirby presentation.

For the original actual parent model, a sufficient genuine bridge must
construct a marked one-handle presentation, for example:

1. An actual four-ball model, a standard properly embedded dotted slice
   disk, and its tubular neighborhood, with the rounded or explicitly
   collared deleted-disk complement.
2. An actual orientation-compatible homeomorphism from the plumbing space
   to that complement, tracking the retained `outerMark` as the appropriate
   signed Whitehead attaching region. Absolute homotopy type S¹ is not a
   substitute for this marked-pair statement.
3. Along the actual parent generator, the **whole transverse** comparison
   with `T`, or an explicit normal-parallel homotopy in the corresponding
   standard-circle complement. To obtain zero, the transported constant
   normal parallel must be proved nullhomotopic there. If it has a nonzero
   calibrated integer, a later actual fiber-twist correction can repair it;
   its integer must first be computed, not declared zero.

The most concrete next lemma in the present raw quotient appears to be a
**marked cut-open-ball comparison**. The outside slice
`Re(base)=0` is exactly an interval `[-3,3]` times the normal disk and misses
both holes because its distances to ±1 are at least one. It is a candidate
one-handle co-core. Cutting along it leaves two outside halves, each a
half-disk with one off-center hole times the normal disk. An explicit
radial-roof annulus parametrization from the hole center would turn those
two halves into collars of the actual local crossing ports. Absorbing these
collars reduces the cut-open space to the actual closed cross. Its radial
gauge is explicitly

```
min (max (‖z‖/R) (‖w‖/r)) (max (‖z‖/r) (‖w‖/R)),
```

which suggests a concrete four-ball parametrization. The crucial additional
obligation is to track the cut faces, full parent tube, and retained outer
mark through that comparison. None of these cut-open/homeomorphism claims
has been added as a field or asserted as a proved theorem in this batch.
The `geometry_replacement` agent is independently assigned the actual
parent bridge, so this batch does not duplicate that construction.

The reference `Topology/Handle/Defs.lean:7–39` supplies standard handles,
attaching/belt regions, core and co-core inclusions. It has no theorem
identifying the actual self-plumbing quotient with a dotted-slice
complement. A narrow search of the available topology source found no
Kirby-linking/zero-framing theorem for this model. The existing PL solid
torus longitude results require combinatorial subsets of ℝ³ and do not
provide the missing actual pair map or Whitehead marking.

## Verification and limits

The frozen source SHA-256 is
`5d7aa9471bf2ac53d9ed0aaeb15c7d123181ccac191402d3d5e41173f71993fc`.
Official Lean 4.35.0 fresh-object compilation has zero diagnostics. All
45 public declarations were queried, with only `propext`,
`Classical.choice`, and `Quot.sound`; 4,977 actual header-source hashes and
5,015 total tracked hashes were unchanged. The checker found no forbidden
tokens or unresolved imports. Commands and fresh objects are recorded in
`evidence/verification.json` and `objects/`.

The batch is an independently specified standard reference with an actual
complement contraction, not a proof of parent Kirby zero, preferred child
framing, global relative intersection invariance, Casson-handle
standardness, or the complete original four-dimensional theorem.
