# Bounded DS005 → DS001 consumer analysis

This is a source/semantic review, not a new Lean proof or acceptance of the
large DS001 sources. The frozen intake is unchanged. Exact observed source
hashes are in SOURCE_READS.json. This reviewer authored the enclosing-core
lemma; its separate nonauthor peer supplies that dependency's review.

## What DS005 supplies

The unconditional public DS005 contract constructs an ambient H fixing the
original compact B, with the ORIGINAL j''K.space contained in H''range u,
and compact moved closure. Thus v = H ∘ u is an actual enlarged open cell;
on every original coordinate x with u x ∈ B, v x = u x. B can be a genuine
compact incoming product collar, not merely a set of vertices. With a vertex
q of jK outside range u, v reaches a point the old cell did not reach.
This is actual finite geometric growth, not a change of coordinates inside
the unchanged old image. Contractibility of the original ambient M is a
real hypothesis; this is not the unrestricted connected-manifold result.

It does NOT imply jK ⊆ H''r.tube when only range u is being engulfed, even if
C ⊆ r.tube. A cell containing a spine is not a product neighborhood whose
axis is that spine. Nor does compact support place that support in a chosen
corridor or outside the previous exhaustion shell. DS005 supplies no exact
parameterization of a new axis, matching of arbitrary TOP chart transitions,
local finiteness of infinitely many corrections, or compact escape.

## The actual DS001 inputs already encode the missing tube

TubeAssembly.lean:3806 FlatChartFamily has an ambient U ≃ₜ ℝ×ℝ³, the full
halfspace preimage T, T closed in ORIGINAL M, disjoint T, and locally finite
U. It has no original center input; anchoring must identify the original
point and place it inside the actual omitted disc.

AnchoredTubeGeometry.lean:555 RegularRayChart already supplies F on the WHOLE
ℝ×ℝ³, IsOpenEmbedding F, properness on the WHOLE halfspace, and the exact
equation F(1+t,0)=ray(t). This is the hard single-tube geometry, not a weak
proper-path hypothesis. Its closedness, normal coordinate, and center are
then obtained at lines 567–647. At 769–806 RayStraighteningExists assumes a
RegularRayChart for EVERY prescribed ray inside its corridor. Consequently
the family producer with that assumption is a conditional consumer.

The ambientExtend construction at 2265 gives the NEW ray H ∘ r.ray. It does
not preserve an original prescribed ray except where H fixes it. It inherits
properHalf from the already supplied r. Finite collars are different: fixing
the actual compact collar B preserves all its points and coordinates, and
DS005 genuinely supplies that much. A whole noncompact halfspace collar is
not a compact B and must not be substituted silently.

CollarExtension.lean:54–83 uses p=0 and discards both target containment and
compact support. Its resulting collar-retention statement admits H=id and
r'=r. The immutable TubeBridge at 5a922154 likewise discards target
containment. Its three conclusions hold with H=id: the compact moved
closure is empty and the collar stays in the old tube. These statements
therefore establish no new growth, regardless of the theorem used inside
their proofs. The live TubeBridge observed during this review already
restores the cell-containment clause; that is a stronger consumer but still
has the cell-versus-tube and already-supplied-RegularRayChart boundary.
Neither TubeBridge version is included in the four-module DS005 gate.

CoherentOpenStages at 651–758 assumes exact overlap agreement on increasing
open stages; its assembly does not construct those stages. The shell
closedness lemma around 940 assumes local finiteness of their image shells.
CompactEscape at 1015 explicitly stores the missing inverse-image bound.
These are useful sufficient criteria, not an automatic infinite continuation
of the finite engulfing output.

## Original source and the freedom to choose

I read the local primary OCR form-feed pages 25–27 (printed 307–309), not
only the handoffs. At p307 step 6 the original bad centers p_i are fixed.
At p308 step 7 the paths are CONSTRUCTED to be locally flat and disjoint;
normal tubes are then constructed, each containing a small disc about its
original point in its interior. At p309 the tube isotopies give an isotopy
of M INTO an open subset missing the discs. The text does not require
straightening an arbitrary previously prescribed wild proper path.

Thus new paths may be chosen if they still start at the ORIGINAL centers
and satisfy the required avoidance and escape properties. This does not
authorize replacing a prescribed incoming collar or an already specified
omitted disc by an unrelated one. In a construction with a prescribed
collar, retain its actual parametrization. If the application has fixed
discs, prove their inclusion in the omitted discs or the legitimate
shrinking/replacement step separately.

TubeAssembly.lean:2708 TubeChart and :2761 lashof_p309_from_tube_charts already
accept the weaker intrinsic closed tube T ≃ₜ HalfSpace 3 with interior,
frontier and disc matching. The stronger whole ambient chart of
FlatChartFamily is not necessary for that consumer. The original source
calls for the center in the INTERIOR; putting it at the end-face of
[0,∞)×D³ is insufficient. The target sketch at TARGET.md:390 incorrectly
asks a finite segment's tube inside an arbitrary neighborhood to be an
M-closed whole halfspace. A precompact neighborhood cannot contain such a
closed noncompact set. Finite stages should have compact cylinder topology.

## ONE next bounded producer obligation

Prove a **relative finite capped-cylinder extension to a genuinely new
endpoint**, before another global-ray wrapper. The following exact finite
target chooses the continuation, and makes no assertion about a prescribed
whole path.

Write V=ℝ×ℝ³, A=[-2,0]×closedBall(0,1/8), D=[-2,3]×closedBall(0,1/8),
a=(1,0), p=(-1,0). Given actual open embeddings u,v:V→M, v=u on A, and
q∈range v with q∉range u, construct a homeomorphism g:V≃ₜV such that

* g is the identity on the WHOLE original A;
* v(g(a))=q;
* closure{x | g(x)≠x} is compact;
* c:D→M, c(x)=v(g(x)), is a closed embedding and agrees with the ORIGINAL
  u on A, its image lies in range v, and q lies on its interior axis;
* u(p) is an interior ambient point of c(D), and c(D) is compact.

The agreement means explicitly ∀x∈A, c(⟨x,A⊆D⟩)=u(x). The inclusion
q∉range u forces a real new portion of the finite tube; the old tube itself
cannot witness this result. No RegularRayChart, properHalf, desired product
homeomorphism, or desired zero-section is an input. The new geometric proof
is the relative point move g in the complement of the actual compact convex
collar A, followed by the explicit full product c, not an assumed embedding
certificate. This is a proposed theorem to prove, not a claimed Lean result.

DS005 supplies the v=u-on-A premise by using B=u''A and a charted finite edge
with q as an original vertex. It does not supply g. The continuation axis
c(t,0) is freely chosen; it need NOT be the original jK. If retaining that
entire original spine or its parameter is required, this finite target does
not discharge that stronger obligation. It also does not claim a prescribed
arbitrary corridor, simultaneous disjointness, or countable escape. Those
remain explicit next-stage geometry, not fields to assume in this lemma.

Actual finite nonvacuity (mathematical formula, not a new compiled fixture):
take M=V, v=id, u(s,y)=(f(s),y), where f(s)=s for s≤0 and
f(s)=s/(1+2s) for s≥0. Then range u=(-∞,1/2)×ℝ³ and u=id on A. Take
q=(2,0), which is outside range u. Let h be the increasing piecewise-linear
homeomorphism of ℝ with breakpoints (0,0),(1,2),(3,3), equal to id outside
[0,3]; let χ(y)=max(0,1-‖y‖), and set
g(s,y)=((1-χ(y))*s+χ(y)*h(s),y).
Each first-coordinate map is an increasing onto homeomorphism with slopes
at least 1/2; this uniform bound gives a continuous inverse. g fixes A,
g(1,0)=(2,0), and its moved closure is in [0,3]×closedBall(0,1).
Thus c is a genuine compact four-dimensional cylinder crossing the old
cell boundary, with the original full collar fixed and q on its axis.
The required original-center point (-1,0) is interior. This verifies the
proposed finite contract is nonvacuous without assuming a global ray tube.

Relevant reusable sources, not a claim that they prove this whole target:
the actual compact-support chart extension in
DifferentialGeometry/Topology/Homeomorph/CompactSupportExtension.lean:82;
the bounded local shear/corner producer CorridorSupportedCorner.lean:48;
the existing explicit shear examples in AnchoredTubeGeometry.lean:1309–1427.
The universal relative move for arbitrary q must actually be constructed;
repeating the already available shear example is not that proof.
