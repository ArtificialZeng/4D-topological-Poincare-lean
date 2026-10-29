# Independent bounded review: full-parameter native marked collar

**PASS_WITH_SCOPE. No material semantic defect found.** This accepts the
literal marked chart's entire parameter-product open embedding, actual closed
solid-torus embedding, and SAME-original specialization. It does not establish
global obstacle isolation, identify a prescribed Whitney framing, compute or
kill an obstruction integer, or identify a full standard kinky handle.

Fixed root proof: `29e82d5ce6765dcb5dede5b608f3b995ad21b9ac`; geometry helper:
`b14ab12ab5b3b513127e50662bb3f8b19d0521b2`. Frozen original raw:
`576237135d3dfbdaa832eb3d7f37ab0b86ed5776`; generic raw:
`330c818ff262c460af60a52e34f8a22d282d9aa0`. All eight new source modules and
their successful receipts are bound in `SOLID-TORUS-REVIEW.json`. The reviewer
wrote no mathematical/environment source, started no other model, ran no Lean,
and did not re-audit the previous GL2 chain or whole library.

## Literal parameters and the entire genuine source product

`MarkedBoundarySolidTorusTarget.lean:11–24` defines the annulus as the actual
metric thickening of the whole unit circle, and fixes
`Hmark(z,w) = c(z,beta+w)`. There is no angle branch, replacement circle,
rescaling, normal rotation, or selected source reparametrization. The closed
map is literally the same formula on `Circle × closedBall 0 (radius/2)`.

`MarkedBoundarySolidTorusCore.lean:45–76` uses compactness of the entire image
`u -> (u,beta)` inside c's **actual open source**. One positive epsilon thickening
is contained in c.source. The chosen delta=min(a/2,epsilon/2) and radius=epsilon/2
are positive, with delta<a. For every point of the full annulus-times-ball,
the source first coordinate is delta-close to a genuine unit-circle point and
the second differs from beta by precisely w. The actual product maximum norm
therefore puts `(z,beta+w)` in the epsilon thickening. This supplies every
product source-membership assertion, not merely membership on the zero circle.
The inverse triangle inequality proves the radial collar condition throughout
the whole thickened annulus (Core lines 79–85).

## Native smoothness, local diffeomorphisms and global open embedding

Core lines 12–22 build the actual additive Diffeomorph and prove its function
is exactly `(z,w) -> (z,beta+w)`. Lines 28–42 transport only the standard
complex-product **SOURCE** charted-space/model tags via their proved equalities.
The native target charted space/model JFour and underlying function do not change.

`MarkedBoundarySolidTorusMain.lean:19–39` restricts that same composition with
c to the true open product. All composition hypotheses use the proved full
source membership. This gives native product smoothness and a genuine local
diffeomorphism at every product point; no invertibility-only shortcut is used.

Crucially, Main lines 40–48 separately prove the **whole product is an open
embedding**. The source inclusion into the ambient product is open, the actual
shift is a homeomorphism, its lift to c.source is an open embedding, and the
restriction of the original partial chart to c.source is an open embedding.
Their composition supplies global injectivity and openness on the entire
product. The argument does not extrapolate global injectivity from local
diffeomorphisms. Lines 81–84 use the retained collar equality to prove
Hmark(z,0)=cap(z) on the whole annulus.

## Genuine closed solid torus and compact physical image

Main lines 49–59 put every literal closed-domain point into the same open
product. The unit circle is in its delta-thickening, while
`norm w <= radius/2 < radius` uses positive radius. The actual inclusion is
continuous and injective as a map of the original product subtypes.
Lines 60–65 then compose it with the global open embedding to prove continuity
and injectivity of the exact closed-map formula.

The closed source is the genuine compact Circle times a closed ball in the
proper complex plane. No compactness/topology instance is newly postulated.
The inspected pinned Mathlib compact sphere/closed-ball instances and
`Continuous.isClosedEmbedding` require precisely this compact source and the
existing Hausdorff target. Thus Main lines 77–79 prove all closed source points
are valid, the literal map is a CLOSED EMBEDDING, and its whole range is compact.
Positive radius prevents a degenerate/empty normal-disk argument.

## Exact original inputs and unchanged old ledger

`OriginalMarkedBoundarySolidTorusAssembly.lean:28–45` reads the same original
cap/a/hmark, supplies source membership from the actual incoming marked-chart
annulus and unit membership, and applies the generic geometry at a/2>0 to the
cap component of the old collar equality. It reconstructs the first 18 fields
using exactly the same local values. The complete remaining hRest is transported
by the same-witness Exists.imp and And.imp_right, finally mapping h to
`(h,hphysical)` without opening or rechoosing the old normalization.

The new Ready predicate was mechanically compared with the whole fixed old
`OriginalCanonicalBoundaryJetReady`: they are identical modulo whitespace,
with only the literal solid-torus certificate appended for that same cap,
ieMarkedChart, beta and a/2. Thus full F/g witness, d0/cap/a, every previous
finite/native record, selected epsilon/N/Z/G'/comparison D, Pcap/Gcap, selected
SDR U, and every old cut remain unchanged. No new comparison or normalization
producer is rerun. Assembly lines 47–72 keep the same F/g and pair witness;
forgets remove only the appended certificate.

`OriginalMarkedBoundarySolidTorusMain.lean:9–19` actually supplies the proved
`markedBoundarySolidTorusTarget_holds` to both conditional assembly helpers.
The final exact raw takes only original T/hT/w on the same ieSet and native
lChartedSpace/lIsManifold. hGeometry, collar/source success, an embedding or
an obstacle-isolation premise is not left on that original-only result.

## Bounded verification and limits

All eight new source files match their fixed Git proofs; both raw files match
their pre-producer freezes. Independent read-only receipt checks cover current/
pre/post/snapshot sources, successful zero-warning logs, objects, environments,
wrappers and first effective providers. The unique helper copies have the same
compiled bytes. Narrow primary/provider bindings were checked without redoing
the previous GL2/baseline audit. The actual root gate source checks all owned
declarations, safety/std3, strict value/type closure, 13 supplier uses and five
literal raw types. Its ALL71/private0/generated17/closure99486/std3/no-unsafe
is cited root kernel evidence, not a reviewer rerun.

The prior boundary-jet proof `9e779ebf9b991d12525240b09c6e8496fe40500d` is used
as the fixed parent and preserved literally. Its direct frontier-line
consequence is not counted here as a newly resolved independent proof chain.
This certificate does not equate the marked chart map with G'.H off the zero
section, or isolate its image from other distant cap/g sheets or obstacles.
Those require the next actual geometric separation/shrinking work. Prescribed
Whitney identification, actual integer value/zero, full marked standard-block
recognition, DET, infinite Casson/shrinking, marked cancellation, SAME-W product
and full Poincare remain unproved by this delta.
