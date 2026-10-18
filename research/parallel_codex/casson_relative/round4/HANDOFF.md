# Round four: global embedded page quotient; compression still open

**The full setwise actual ball/attaching-solid-torus pair remains unproved.**
No zero-framing conclusion, invariant obstruction, corrective tube, ambient
unknotting homeomorphism, or pointwise marking extension is claimed.

The eventual consumer is unchanged: for every `sign : Fin 1 → Bool`, on the
SAME `FiniteSingleCancellation.Filled sign`, construct a homeomorphism to

```text
closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius 1) ×
closedBall (0 : ℂ) GlobalSelfPlumbing.normalRadius
```

that carries the ENTIRE range of

```text
a ↦ CoreFramedTubeBridge.parentInclusion sign
      FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
      (FiniteCorrectedOuterMark.correctedMark sign a)
```

onto the full standard outer solid torus, including its closed normal-disk
edge. Arbitrary geometric Casson standardness and Poincare remain unproved.

## Checked construction and actual final consumer

The final result is
`Round4ActualParentPage.exists_finite_parent_page`.
It has NO page/disk/pair existence hypothesis. It constructs a closed embedding

```text
E : PageDomain (sign 0) → FiniteKinkPlumbing.Space sign
```

whose image is in the preimage of the physical single-parent boundary under
the existing whole-parent `CoreFramedTubeBridge.SingleKink.homeomorph sign`,
and whose image contains EVERY original finite-tube point

```text
ExplicitFiniteGeneratorTubes.tube sign 0 (theta, (u : ℂ)),
theta : loopCircle,   -tubeRadius sign ≤ u ≤ tubeRadius sign.
```

The two edge circles `u=±r` are included. The transport to the finite parent
explicitly calls the existing whole-tube equation `homeomorph_tube`; there
is no silent replacement by the older chosen-tube FilledParent.

`PageDomain` is the explicit adjunction of the actual outside pair of pants
and a closed local annulus. Its two attaching-circle maps are written down.
The local-annulus/outside-graph cross fibers are proved to be EXACTLY these
two original port circles using the actual parent quotient relation. Thus
`pageHomeomorph` and `pageEmbedding_isClosedEmbedding` prove a genuine
embedding of that quotient, with no extra intersections of its two pieces.
The exact image is the union of the full outside graph and full local
annulus. No surface-classification or local-flatness theorem is claimed.

The actual construction consumed by the final result is:

* A supported homeomorphism of the actual parent boundary sends the entire
  existing radius-`r` tube to a smaller radius-`d` tube by
  `(theta,w) ↦ (theta,(d/r) • w)` on EVERY closed transverse disk point.
  It fixes the entire retained outer collar, including all edge points.
  Its support uses the existing protected closed tube, which is strictly
  wider than this finite tube, and its actual open interior. Extension by
  identity is justified by that open interior and the proved frontier fixing.
* The actual Bezier base has a proved narrow CLOSED embedded planar strip,
  including both full endpoint faces. Its upper-half-plane membership and
  strict port avoidance at interior times are proved. These follow from the
  existing planar inverse charts and injective core, not from projecting the
  three-dimensional tube embedding.
* A genuine real correction is constructed on the ENTIRE pair of pants by
  Tietze, after proving continuity and EVERY fiber/intersection compatibility
  on the union of both complete inner circles and that closed strip. With
  `epsilon = ±1` and `c = phaseConstant`, its values are

  ```text
  h(1+v)  = epsilon * arg(2+v),
  h(-1+v) = epsilon * (pi + arg(2-v)),
  h(gamma(t,u)) = normalAngle(t,u,0) - c
                   + epsilon*(arg(gamma(t,u)-1)+arg(gamma(t,u)+1)).
  ```

  The negative-hole branch is genuinely continuous around the whole hole.
  The argument identities at both complete strip endpoints are proved.
  The nonzero field uses the product of the two actual hole phases,
  multiplied by the exponential of this correction. It does not use
  `FiniteCorrectedSection.normalField`.
* This field gives an embedded unit-normal graph in the actual outside
  boundary. It matches both complete local-page boundary circles and the
  whole outside real strip. The local annulus has physical equation
  `beta + epsilon*alpha = c`; its entire local real strip lies in it.
  Both full port equations are proved, including the signed conjugating
  swap for a negative kink.
* The two page pieces are glued and their quotient is embedded. Their two
  actual periodic strip families are then pasted around EVERY longitude.
  Pulling this embedded quotient back by the supported boundary homeomorphism
  gives the original radius-`r` real annulus in the same parent. Finally the
  proved whole-parent comparison transports it to the actual finite parent.

This pullback is why no smaller-radius Filled quotient is needed. No map
between filled models has been assumed or used. The round-three caps remain
at `±r` in the ORIGINAL child. No new interior caps were declared boundary
caps, and no parent-collar extension or handle-gluing descent is claimed.

## Exact constructive gap before compression

The final theorem proves CONTAINMENT of the full real annulus in the page,
not equality of the page/tube intersection. For the actual finite-parent
embedding `E`, the next necessary set equation is

```text
range E ∩ range (the complete original radius-r tube)
  = { tube(theta,(u : ℂ)) | theta arbitrary, -r ≤ u ≤ r }.
```

The reverse inclusion has been constructed; the exclusion of nonreal
transverse parameters remains unproved. The natural next proof is to use
the outside field equation and the local physical angular equation to force
`Circle.exp v=1`, then `v=0` from the actual small-radius bound, while retaining
all port cases. This is not a new framing ansatz or an invariant obstruction.

There are further geometric obligations:

1. Attach and authenticate the outer radial annulus from the outside graph's
   boundary at normal radius `normalRadius` to the original attaching core
   at normal coordinate zero. The present quotient has the former boundary;
   it is not yet a page with that core as its boundary. No additional
   pointwise outer-phase normalization was imposed, since the setwise pair
   is the first target.
2. Prove the required surface/local-flatness and two-sided neighborhood
   properties on the glued actual page, including its boundary and seams.
3. Remove the page's intersection with the OPEN original attaching tube and
   glue the two round-three ORIGINAL-radius boundary caps. A concrete desired
   subset of the same Filled quotient is the retained page exterior under
   `parentInclusion`, union `range(cap false)` and `range(cap true)`. Prove
   that it is an actual embedded locally flat disk. This gluing and disk
   recognition have NOT been carried out.
4. Construct the ambient normal-neighborhood/sphere homeomorphism, with
   inverse, taking the WHOLE retained solid torus to an unknotted standard
   torus; only then extend to the ball. A spanning core or framing degree
   would not substitute for this full pair.

There is no claimed obstruction at this checkpoint. It ends with an actual
global embedded quotient and original full-annulus containment, rather than
with only a local radius map. It has not completed compression or the pair.
The rejected consultation advice and the adjoined-roof homology were not used.

## Exact reproduction and provenance

From the assigned worker directory, run sequentially:

```sh
python3 round4/compile.py ActualBoundaryShrink.lean
python3 round4/compile.py ActualPageStrip.lean
python3 round4/compile.py ActualOutsideCorrection.lean
python3 round4/compile.py ActualOutsidePage.lean
python3 round4/compile.py ActualLocalPage.lean
python3 round4/compile.py ActualParentPage.lean
python3 round4/compile.py AxiomAudit.lean
```

The wrapper uses `round4/environment.json`, the absolute official Lean
4.35.0 binary, and ONLY `round4/objects` for new objects. The observed official
commit is `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; pinned Mathlib remains
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

All final whole-source checks have exit code zero and EMPTY diagnostics.
Every public declaration is queried in the compiled `AxiomAudit.lean` and
has only `propext`, `Classical.choice`, and `Quot.sound`. Exact final commands,
full diagnostics, source/object hashes and complete axiom output are in
`evidence/verification.json`. `public-declarations.json` records audit coverage.

Every imported old `.olean` path is in `evidence/imported-caches.tsv` and
`evidence/cache-reuse.json`; every research object is hashed. Reused research
objects are ReferenceCancellation, SingleKinkCancellation,
FiniteSingleCancellation, StandardCutTriangularCoordinates, TriangularBody,
TriangularBodyBall, CoreCutNormalization, SliceFoldComparison,
CoreExplicitCancellation, ExplicitCorrectedAttachment, FiniteSingleRadial,
FiniteSingleGlobal, OuterCutBands, Round2ActualOuterLift, Round2ActualRoofTori,
and the frozen round-three ActualSurgeryBoundary. Toolchain, package,
canonical formal and differential-geometry caches were reused at the recorded
paths, not recursively rebuilt. No old object was overwritten.

`prior-freeze.json` preserves the prior source/output/evidence hashes;
verification checks that all compared files are unchanged. Failed elaboration
logs and snapshots remain under `evidence`, including the unavailable optional
Pi.Bounds cache import; that import was removed in favor of an already cached
trigonometric bound. No dependency cache, toolchain or global configuration
was changed. All writes were NEW files under `round4/`. No agents, extra
workers/terminals, commits, publication or submission were started.
