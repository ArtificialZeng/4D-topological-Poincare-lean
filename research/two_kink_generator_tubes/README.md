# Two disjoint actual boundary product tubes in the two-kink quotient

These eight new research sources consume the frozen canonical 225-module
chain and the independently frozen `LocalPlumbingPortSwap` helper. No
canonical source, earlier frozen study, port or marking was edited. The
only geometric parameter is `sign : Bool → Bool`. Namespace:
`Poincare4D.TwoKinkGeneratorTubes`.

The final maps are literal closed product embeddings

```lean
boundaryTube (sign : Bool → Bool) (k : Bool) :
  C(loopCircle × closedBall (0 : Plane) (radius sign k),
    TwoKinkBoundary.BoundarySpace sign)
```

with `radius_pos`, `isClosedEmbedding_boundaryTube`,
`disjoint_boundaryTubes` for the two entire images, and
`isOpenEmbedding_interiorBoundaryTube` for the complete open-disk
restrictions. Thus the products are actual open product neighborhoods in
the literal physical boundary, including the seams. Tube existence,
closed embedding, source coverage or boundary membership is not an input.

## Why the earlier small annuli do not suffice

The previously frozen atlas comparisons only contain outside annuli
`R ≤ ‖z‖ < R+1/32` around each old hole. The old outside generator midpoint
is `γ(1/2,0)=7i/16`, whose distance from either old center is greater than
one. Therefore even the central circle is absent from those small annular
images. Shrinking the old tube's transverse radius cannot fix that.

The present common model instead contains the entire local plumbing and
an actual outside corridor `|Re z|<11/8`, `|Im z|<1/2`. This corridor
contains both complete attaching faces and the entire actual outside
central arc. It is used only where needed; the whole old outside disk is
not asserted to fit into a new one-kink region.

## Explicit planar and port geometry

`PlaneCompression.lean` proves the continuous homeomorphism

```text
squeeze x = x - (2/3) max(-3/4, min(3/4,x))
unsqueeze x = x + 2 max(-1/4, min(1/4,x)).
```

They are actual two-sided inverses. On the two old hole neighborhoods,
squeeze is precisely translation by `±1/2`; its slope is `1/3` in the
middle and `1` outside. Applying it to the real coordinate and preserving
the imaginary coordinate defines a homeomorphism of the entire complex
plane. Its shifted copies place each pair in the group centered at `-1`
or `+1`. Whole open-hole membership has the proved exact inverse formula.

The side conventions are genuinely reversed: old `center false=+1`, while
new `center(k,false)=groupCenter k-1/2`. Consequently the common outside
map sends a full old port with side `b` to new side `!b`. It is paired with
the actual signed physical local swap, which exchanges both local ports
without changing either port's circle or normal-disk parameter. A trace
permutation equivalence is explicitly applied to both attaching maps.
No false identity-on-ports equation is used.

`GeneratorCorridor.lean` proves the shifted corridor images are disjoint
and miss all four actual holes. Their entire images lie strictly inside
the outer radius-three disk. `CorridorEmbeddings.lean` proves actual open
embeddings of the outside pieces: its range calculation constructs the
actual inverse representative and checks every old and new hole. The
combined sigma-family remains an open embedding, since its two images
are disjoint. The full torus face equations are explicit.

`CommonGeneratorBlocks.lean` constructs the actual common ordinary
adjunction. There are proved open embeddings into the disjoint family of
old one-kink spaces and into the single actual two-kink quotient. The
existing quotient-coordinate theorem supplies the full representative
preimages and openness from the proved component maps and full seam
identities. Every whole local patch is present. In particular this is not
an assumed embedding of a one-kink block into the target.

## Actual tube construction and boundary

`TwoKinkGeneratorTubes.lean` proves membership of the entire old center
circle in that common open image. Compactness of the circle, continuity
of the already constructed old protected tube, and the actual open common
image yield a single positive transverse radius for each kink. A further
closed-disk restriction gives a continuous lift through the actual range
homeomorphism. Transport to the two-kink quotient is injective because
the common map is injective. Compactness and Hausdorffness then give a
closed embedding. Equality of points in the two transported products
would force equality of the old disjoint sigma indices, proving
`disjoint_tubes` for their complete images.

`TubeBoundary.lean` proves, on every representative of the common
adjunction, that the new point is in the literal two-kink physical boundary
if and only if its old model point is in the old physical boundary. In
the local case this uses the proved signed-swap boundary invariance. In
the outside case both bases have norm strictly less than three, so both
boundary predicates say exactly that the unchanged normal coordinate has
norm `r`. Hence the entire transported closed product, including its
transverse edge, lies in the already defined actual physical boundary.

`TubeBoundaryInterior.lean` restricts the two actual open embeddings to
these matching complete boundary preimages. The actual interior tube is
therefore an open embedding into the literal boundary. This is derived
from the old actual open product and these actual comparison maps; the
boundary identification is not supplied as target data.

## Exact center and actual core projection

`TubeCoreCoordinates.lean` provides exact formulas on both halves of each
center circle, including the endpoints:

- the first half is the actual local inclusion of the signed port swap
  applied to the old physical local arc;
- the second half is the actual outside inclusion of the squeezed old
  outside arc, with its complete normal coordinate unchanged;
- under the proved whole-space core homotopy, every local-arc point stays
  in that same indexed local patch under its original local homotopy;
- every outside-arc point keeps its precise squeezed complex base and
  contracts its normal by `1-u` for every homotopy time `u`.

At time one, `projectedCoreCircle` is an actual continuous map into
`range (TwoKinkCore.coreDisk sign)`, with the two corresponding pointwise
arc formulas. Thus the index and all physical coordinates are retained,
not hidden behind an unspecified choice of a tube or projected loop.

The stronger comparison of these projected loops with the previously
specified real-axis `TwoKinkCoreCircles.circleMap` parameterization is not
proved in this batch. No fundamental-group free-basis theorem or preferred
zero-framing comparison is inferred. General branching, arbitrary finite
towers, relative Casson-handle standardness and final four-dimensional
recognition also remain separate results.

## Verification

The reproducible author gate is:

```text
python3 research/two_kink_generator_tubes/verify.py
```

It rebuilds all eight entire sources in dependency order with official
Lean 4.35.0, to fresh author objects, then queries every public declaration.
`evidence/verification.json` records the exact toolchain, commands,
diagnostic logs, declaration counts, import-header closure and before/after
hashes. `source-freeze.json` records the eight final source hashes. The
archived `unused-local-port-swap-draft.lean.txt` is unused, is not a Lean
source, and is not part of the verified import closure. The actual helper
is the independently frozen geo-authored `LocalPlumbingPortSwap`.

Author gate final result: **PASS**. All eight whole-source logs are empty;
all **141** public declarations (**24+11+24+26+20+8+14+14** in build order)
have only `propext`, `Classical.choice`, `Quot.sound`. Forbidden tokens are
absent, all **5,061** resolved import-header source hashes stayed fixed,
and there are no unresolved imports. This author evidence does not replace
root's independent peer review.
