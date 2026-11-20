# LEAD-R16-CX-H2-A2A handoff

## Frozen constructor on the actual cap

```lean
Poincare4D.A2X.boundaryCollar :
  ∀ {P : Type} [TopologicalSpace P] (U : Opens P),
    Poincare4D.H2R5.BoundaryCollar U
```

Import `A2XCollar`. The result is a term of the frozen type in
`H2R5TargetR21` and uses the same literal `W U` as R2. The producer
`boundaryCollar_nonempty` establishes inhabitance for the cap at the entry of
the anchored realization, independently of the existence of the H1 outputs
or of any slab data.

The single continuous map embeds `(P ⊕ U) × [0,2]`. For parameter `a`, it
has cylinder coordinates `(p,a/8)` at the bottom and `(u.val,1-a/8)` at the
top. Its parameter zero recovers the existing `bottom` and `top` maps.
The two strips have disjoint open ambient neighborhoods. Their exact ranges
are the points with level at most `1/4` and the points over `U` with level
at least `3/4`, respectively. Their union contains an ambient neighborhood
of the actual boundary. Here level is the vertical projection `x.val.2`
viewed in `ℝ`. The frozen structure has no independent Morse-level equation.

Import `A2XSmooth` for `boundaryCollar_smooth` in the actual product atlas
restricted to `CappedBoundary.cappedOpen U`. The two branch differentials
have continuous left inverses by `bottomStrip_split` and `topStrip_split`,
including at both endpoints of the width-two parameter. The source uses
the standard interval charts and the inherited charts on the open cap.

## Exact A2b input

Use `K := Poincare4D.A2X.boundaryCollar U` in the following consumer
interface. With `L : H2F.Layout w` on the chosen anchored output, construct
`S : H2F.SlabLayout L` with `S.collar := K` and
`S.Yslabs, S.Qslabs : ℕ → H2F.SlabPair K`. Each pair has away and
toward pieces and a `CarvedSlab K` witness for each. Each carved slab
requires a compact base, two ordered parameters in `[0,2]`, the image
formula for its carrier, the endpoint images as its two marks in either
order, and full collar lines for its side.

For chunk `i`, `SlabPushR2 S i` specifies the two inclusions into
`w.whole i`, one map `push : C(unitInterval × w.whole i, W U)` starting
at the inclusion, a closed embedding on each time slice, and
`∀ t x, x.val ∉ range K.map → push (t,x) = x.val`.
`A2TargetR2 L S E` then specifies the Y⁺, Q⁺ and joint carrier formulas,
avoidance of the slab interiors at time one, towards containment,
the four `SlabOn` incidences, and the nonempty away extension at some
index. The A2a result supplies `K` and its single embedding to those types.
The carved pieces and the push remain open A2b obligations.

## Official verification

- `A2XCollar-002.json` exited 0 with the frozen constructor, disjointness,
  range formulas, and boundary neighborhood.
- `A2XSmooth-001.json` exited 0 with smoothness of the joint map and split
  differentials on both strips.
- `A2XAudit-001.json` exited 0. It checked the exact frozen output type
  with its topology parameter, the smoothness and immersion certificates,
  and the specialization of `SlabLayout.mk` and `SlabPushR2.fixed` to this
  collar. It covered 50 owned declarations and 31,480 dependencies.
  The axiom set was `propext`, `Classical.choice`, and `Quot.sound`.

Both targets are complete. No frozen statement requires a repair for A2a.

# Continuation 2 — A2b and A2

## Exact outputs and non-vacuity

- T1. The continuation addendum to `LANE_STATUS.md` records
  `SlabPushR2`, `A2TargetR2`, and their suppliers.
- T2. `Poincare4D.A2X.actualSlabPush h L i` in `A2XLayout` supplies a
  frozen `SlabPushR2` on the accepted `boundaryCollar U` at each
  selected index. The two inclusions and the compactness proofs use
  the literal anchored H1 tails. The map straightens the normal cylinder
  height while preserving the horizontal coordinate.
- T3. `Poincare4D.A2X.actualA2_holds` in `A2XActual` proves the frozen
  `A2TargetR2` on all indices of an E1 choice. The public entry point
  `Poincare4D.A2X.actualA2_at` packages the actual window choice with the
  same collar, slabs, and push family:

```lean
(O : AnchoredOutput seed) →
  ∃ w : Windows O, E1SelectionR2 w ∧ H6ConsecutiveWindows w ∧
    ∃ (L : Layout w) (S : SlabLayout L) (E : ∀ i, SlabPushR2 S i),
      S.collar = boundaryCollar U ∧ A2TargetR2 L S E
```

The entry point obtains `w` from `e1R2_arithmetic_exists O`.
`side_meets_open_shell` uses the anchored outside point, a resident of
the deeper cut on the specified physical side, the side retraction, and
strict nesting. The actual producers `windowPatches_nonempty` and
`fittedPatches_nonempty` produce compact bases with nonempty interiors.
The construction uses `tail_shell_compact` directly and has no A1
atlas hypothesis. The `AnchoredOutput` input remains the common R2
output supplied by H1 modulo its upstream geometry.

## Geometry and marks used in this proof

Each upper base is a separate compact chart patch in a rectangle inside
raw Q. The Y-away base uses a compact patch over a resident in raw Y and,
at positive first cuts, adds a compact patch outside the first cut.
Consequently index 1 supplies the required nonempty Y-away extension.
The three upper slabs lie in raw Q at the fitted depth. Their entire
inner faces meet pushed Q by `FittedPatches.upper_joins_Q`.
`FittedPatches.yAway_joins_Y` supplies an actual contact point with
pushed Y. The proofs use literal products and genuine vertical sides.

Each slab's inward depth in the cylinder level equals the squeeze
displacement at its physical end. The squeeze stays fixed outside the
accepted joint collar. The proof of avoidance uses the open middle
band and allows equality at its joining levels.
`FittedPatches.Z_carrier_eq_Yplus_union_Qplus` checks the full carrier
union, in addition to the frozen three formulas.

The standalone `RelTriad` markings of Yplus, Qplus, and Z are the
product endpoint and side marks of the fitted slab unions. A3 still needs
intrinsic rounded marks compatible with its boundary data. B1 still needs
the marked incidence and fundamental-group conditions. In the
standalone A2 witness, the B and X slots unused by A2 hold existing
carved pieces. `layoutOf` accepts replacement B/X data.
`actualA2_of_carriers` supplies the same frozen A2 proof for any such
re-marked layout with the same three carrier families. Compatibility with
the later leaves can also require new slab footprint choices.

## Receipts

The official receipts in `build/` are `A2XPush-001.json`,
`A2XSlabs-001.json`, `A2XSide-001.json`, `A2XPatches-001.json`,
`A2XWindowPatches-001.json`, `A2XBand-001.json`, `A2XFitted-001.json`,
`A2XLayout-001.json`, `A2XActual-001.json`, and `A2XAudit2-001.json`.

All ten official builds exited 0. `A2XAudit2` checked the exact frozen
types of T2 and T3, origin of their frozen dependencies, and the identity of
the accepted collar. Its closure walk checked 244 owned declarations and
58,842 dependencies. The only axioms were `propext`, `Classical.choice`,
and `Quot.sound`. Both proof targets are complete.

# Continuation 3 — B1 on the accepted A2 carving

## Obstruction on the exact marks

`Poincare4D.B1X.exposed_Y_frontier h i` in `B1XMarks` produces a point
of `frontier ((a2Layout h).Yplus i).carrier` outside its marked boundary
for every selected index. To get it, choose a resident on the actual
physical upper side of `interior T_first \ T_middle` and apply the
actual time-one push. The point lies at an endpoint of the swept band.
It misses the away slab because that slab is on the opposite physical
side. It misses the toward slab because its physical foot is outside
raw Q, whereas each toward base foot is in raw Q. Compactness makes the
slab union closed, so the band endpoint is exposed at this point.
All standalone marks lie in that closed slab union.
`actualA2_no_A3` refutes the frozen A3 frontier clause on this very
layout for any proposed rounded data. This uses no rounded inputs to
produce the exposed point.

The lead must choose genuine boundary marks or a different carving if
the intended route passes through A3. The accepted
`A2X.actualA2_of_carriers` handles new markings on the same three carrier
families. Its ability to preserve A2 does not supply the new A3 or B1
certificates. This is an incompatibility of the exact standalone
marks with A3. The bare B1 proposition remains open on them.

## T2 — what has been constructed and the exact residual

`OnActualSlabs.lower` and `OnActualSlabs.upper` in `B1XCorner` are
actual `CornerRetractionR2` values for the two frozen Yplus faces, with
region the slab union inside the enlarged carrier. Their deformations
are the affine normal interpolation in the accepted collar and their
retractions fix the actual target marks. `B1XGroups` proves the raw face
inclusions and the landed pushed Y map without a full face-map input.

`B1XFaceDomains.actual_upper_escapes_slab_region` proves that the full
pushed upper raw face is outside the domain of this slab-only
deformation at some point of every selected window. For any index, the
two exact open conditions are:

```lean
(∃ R : CornerRetractionR2 ((a2Layout h).Yplus i) ((a2Layout h).Yplus i).lower
  ((a2Layout h).Yplus i).lower_in, R.region = actualLowerRegion h i)
(∃ R : CornerRetractionR2 ((a2Layout h).Yplus i) ((a2Layout h).Yplus i).upper
  ((a2Layout h).Yplus i).upper_in, R.region = actualUpperRegion h i)
```

The regions are the literal unions of the marked target face and the
pushed corresponding raw face in Yplus. `actual_minimal_regions_nonempty`
produces residents of both actual domains. `actual_face_maps_iff_minimal`
proves that these two conditions are equivalent to inhabitance of the
frozen `SlabFaceMapsR2` on the accepted push. The retractions on the
full regions remain open.

## T3 — raw fundamental groups and exact remaining comparisons

`B1XRawGroups.raw_Y_groups` proves the first clause of frozen B1 at
every index, including zero. `raw_Q_groups` gives the analogous fact
for raw Q. `B1XLevel` builds a compact-level chart by the accepted H1
normalized field, using the two guaranteed staying times, the level
law, and the inverse flow. `B1XCutBands` produces two disjoint signed
open bands around the actual cuts, using an empty band at zero.
`B1XThicken` retracts the open thickening onto the raw closed shell.
Its overlap with the exterior is the disjoint union of the outward
products. Their path quotients are subsingleton by H1's
`frontier_pi1` (improvement 5), including each separate component.
The componentwise marked van Kampen injection then compares with the
simply connected anchored W. `B1XVanKampen` ports the thin-overlap
injection from the local differential-geometry source because its
specific object is absent from the pinned environment. The port uses
the compiled full-groupoid van Kampen extension and its two literal
maps. Improvement 3's relative path deformation on the physical
tail traces was inspected and is available to the eventual enlarged
face comparison. It is unnecessary for the raw shell calculation.

`B1XGroups.three_zero_maps` proves the three frozen zero maps from the
raw Y result, the exact corner deformations and injectivity of the
Yplus marked maps. It compares moving basepoints using the natural
isomorphism on fundamental groupoids. There is no separate pending
zero-map hypothesis.

`B1XResidual.actual_B1_exists_iff` is the exact T3 reduction on the
same selected carving. Its remaining conditions are the two full
face-map inhabitants of T2 at each index, and the two frozen
`Pi1Data ((a2Layout h).Yplus i)` and
`Pi1Data ((a2Layout h).Qplus i)` comparisons at each index. Both
`Pi1Data` families are open. The hypotheses and the obstruction are
at the same `a2Layout h` returned by `A2X.actualA2_at`.

## T4 — throwing audit

`B1XAudit-001.json` exited 0. The audit checked exact types for the raw
Y group clause, the exposed frontier and coverage obstruction, the
minimal-domain equivalence, and the actual frozen B1 reduction. It
checked the frozen declaration origins and traversed 215 owned
declarations and 59,965 dependencies. The only axioms were `propext`,
`Classical.choice`, and `Quot.sound`. All twelve B1X official receipts
in `build/` are source bound and exited 0.
