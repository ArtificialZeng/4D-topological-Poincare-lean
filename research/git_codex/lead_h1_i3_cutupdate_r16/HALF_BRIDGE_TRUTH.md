# The half bridge on linked states

## Obstruction

`HalfToInteriorBridgeLeaf R` asks for a **linked** intermediate state of
complexity at most the old complexity, before the interior move. For a
bottom half attachment, the added arc can create a top relative class.
A bottom relative class from before the attachment can also survive.
A linked family detecting obstructions on both sides has at least two
contours. Each side requires a disk whose lower mark fails to be
represented on that side. A disk with empty frontier preimage is wholly
in the tail, since its lower edge is strictly in the tail. Its linked
comparison and the filled square then give a side representative.
`RelativeWord` uses marks of the specified side. The two sides therefore
require different disk indices.

The obstruction holds for every handle result at the exact outward arc.
Glue the endpoint of the trace retraction to the identity on the old
closed tail. The resulting map to the old tail with the core adjoined
fixes both pieces and preserves the sides. Extend an old detector,
constant on the bottom, across the new arc by the same constant. Extend
a second detector by taking it constant on the entire old tail and
mapping the new arc once around a nontrivial loop. The arc meets the old
tail exactly at its endpoints. A path in the old tail from a top
basepoint to one endpoint and a return path between the endpoints give
the new detected loop. The retraction makes both detectors applicable
to the actual result, independently of the size of its chosen window.

## Linked one-contour instance

Fix an actual realization. Choose a bottom half-space chart in a band
using `actual_band_meets_faces_and_omits_far_top` and openness of the
band. The arbitrary old tail of the frozen statement need only satisfy
`InvUpTo 2`.

1. In a top half-space chart place a standard properly embedded unknotted
   three-disk, with its boundary two-sphere on the top. Remove an open
   normal tube about it. One explicit model is the equatorial three-disk
   in a hemisphere of the unit five-sphere. In coordinates
   `(x₀,x₁,x₂,x₃,y₁,y₂)`, the hemisphere is `x₀ ≥ 0`, the three-disk
   has `y = 0), and the tubular exterior has `‖y‖ ≥ ε`. Projection to
   `(x,y/‖y‖)` identifies this exterior with a half four-ball times
   a circle, and its top part with a three-ball times the same circle.
   Stereographic projection from a point of the equator away from the
   tube gives the local half-space model. Cutting off that distant end
   along a large hemisphere and grafting the model into the actual top
   chart preserves the group, by van Kampen across the simply connected
   hemisphere. The rest of the actual cylinder is simply connected
   after cutting out the chart half-ball, by the same gluing theorem
   and the top deformation of the cylinder to its contractible cap.
   The top meridian generates the whole resulting group `ℤ`.

2. By an interior ambient isotopy move one small transverse normal disk
   of the tube to the chosen bottom chart, just above the bottom. In
   local coordinates the cap direction of that transverse disk is
   perpendicular to the bottom. This move can be made along a compact
   embedded interior arc by a finite chain of chart isotopies and
   preserves the two physical faces. Choose the tube narrow enough
   there that its normal section sits in the chosen chart. From the
   bottom attach a thin finger to the tube along a four-dimensional
   boundary disk. Remove the interior of that finger as part of the
   excluded region and round the joining corners. In the normal
   two-plane choose the finger as a straight narrow strip from the
   normal disk to the bottom and round the two joins. Its union with
   the normal disk is a cap whose boundary in the open half-plane is
   one smooth arc with two transverse bottom endpoints. This planar
   choice extends by a normal three-dimensional thickening of the
   strip inside the chart. The finger itself is a regular neighborhood
   of a proper arc from the bottom to the boundary of the old tube.
   Its two end disks lie in those respective boundary pieces.

3. Removing this finger preserves the fundamental group. The old
   exterior decomposes into the new exterior and the filled finger
   `D⁴ × I`, with overlap `S³ × I` up to a collar. Van Kampen gives
   the isomorphism on fundamental groups. The bottom loses an open
   four-ball and stays path connected and simply connected. The top
   part is unchanged, path connected, and still surjects on the
   ambient fundamental group. The resulting closed tail is connected
   and noncompact, so both of the required invariants hold. The
   rounded tube and finger give a smooth neat frontier. The old
   angular detector, extended to a constant outside the chart and
   carried by the isotopy, restricts to this tail. It is constant
   on the bottom and detects a meridian. Equivalently, one can realize
   a constant detector on the lower physical face using a local
   representative of the normal pair with positive real coordinate
   there. The face sits outside the original tube before the finger
   is removed.

4. In the local normal two-plane choose a smooth disk with one straight
   boundary segment on the bottom. Its complementary boundary arc
   lies outside the deleted region and goes around the normal disk.
   Choose the segment to extend past both ends of the cap. The disk
   contains that cap and otherwise stays in the chart and band.
   The disk boundary can be flattened at the two tips of the straight
   segment, so the whole boundary is smooth there. A smooth planar
   disk parametrization is supplied by smooth Schoenflies. To match
   the two tips to the prescribed upper semicircle, extend an
   orientation-preserving boundary reparametrization radially in a
   collar. Such an extension follows by interpolating its increasing
   angle lift with the identity using a smooth radial cutoff.
   The upper real read is smooth and regular and extends smoothly
   along the bottom beyond the tips. Its longitude reads the required
   upper semicircle. The lower read is strictly in the tail. The
   smooth parametrization embeds the disk, is full rank, and is
   transverse to the rounded cap arc. Its interior is in the
   physical interior. Use the same read for the admitted seed and
   result with constant phase. The frontier preimage consists of
   the one cap arc and its two endpoints. This gives the fields of
   `BoundaryCut`, with the planar cap as its carrier and the missing
   bottom interval as its flat arc.

5. Mark that literal lower path on the bottom. Closing it by a bottom
   path between the tips gives the meridian class. Indeed, the lower
   path together with the straight segment before the finger was
   removed is the meridional circle in the normal plane. Replacing
   the straight segment by the bottom detour in the old exterior
   changes nothing there, because the whole bottom was available
   prior to removing the finger. This equality persists using the
   isomorphism from step 3. The single bottom mark therefore spans
   all relative bottom paths by side paths, powers and homotopy.
   The top inclusion already surjects on path classes with fixed
   endpoints, so the presentation needs no top mark. The lower
   comparison uses identity whiskers. The retained implication holds
   because this read has points in the excluded region. Thus the old
   state is linked and has complexity one.

For this instance any half exchange at the exact arc is an attachment,
since its interior is outside the old tail. The two detectors require
the intermediate linked state to have complexity at least two. This
contradicts the bound in the frozen statement, before its requirement
for a same-mode interior request is used.

## Lean evidence

`half_bridge_conflicts_with_opposite_side_obstruction` has official
exit 0 in `I3UHalfBridgeObstruction-001`. It checks the refutation
from the explicit linked one-contour input, top point, essential
old detector, and outward sign. Its helper
`half_attach_has_two_side_obstructions` proves the two obstructions
for every actual result of the exact first move. The complete
tube-and-finger input above is a geometric construction. Its
coordinate data remain unbundled in Lean.

## Consequence for I3

The linked final-state `LinkedHalfCutUpdateLeaf` has a different
intermediate requirement. It asks for the actual circle cut and a
linked state of lower complexity **after both moves**. It permits the
second attachment to identify the two generators. The example refutes
the certified intermediate count in `HalfToInteriorBridgeLeaf` and
leaves this direct two-move statement open.
