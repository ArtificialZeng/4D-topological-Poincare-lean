# H1I2 plan (before new Lean, 2026-11-16)

## Authority and sources
Claude leads. Work is confined to this directory, prefix H1I2. The original theorem is incomplete.
Read: H1HandleTarget (Program, AfterBatch, improvementGeometry, i2Geometry),
H1HandleTargetR2 (all HandleSiteR2 fields, weak batches, seqProg, i2GeometryW),
handle-leaf SPEC sections 1 and 4, H1Target (Inv1, EndComponents, Inv2, InvUpTo),
and improvement 1 H1I1Components.
Source correction: the requested literal F:3476–3500 was read, but in the supplied
freedman1982.txt it concerns Theorems 10.1/10.2. The I2 discussion is actually
F:3559–3584 (printed pages 440–441). It describes back and forth exchanges and
(5,4) index-one handle pairs, not an already formalized smooth-arc theorem.

## Exact quantifiers
For every type P with the ambient topology, Hausdorff, smooth Euclidean4 manifold
instances, every open U in P, and every OriginalRealization R of U, i2GeometryW R
means: there exists a natural margin d such that for all natural m,n with 0<n,
all subsets X of W U, all N : NeatFrontier U X, if X is closed, InvUpTo 1 n X,
and X is contained in {f > level(m+d)}, then for every natural h with
{f >= level h} contained in X, there exists natural b >= h and a finite number
L of weak batches inside band R m b. Each batch chooses a mode, finitely many
HandleSiteR2 of dimension k=1, disjoint core disks, and an open support O inside
the band containing every core. Every possible handle result must permit the
remaining batches and end with InvUpTo 2 n. The accepted handle theorem supplies
actual results, so the weak universal quantifier is not used vacuously.
Inv2 is BOTH surjectivity and injectivity for Joined classes of bottom-in-X and
top-in-X into X; Inv1 (no compact connected components) must still hold.
The construction sought here is the stronger special case L=1, attach mode,
placements interior or half bottom/top. It implies the frozen W statement.

## Construction and frozen split
1. Study components of X and of X intersect V and V-prime. Neatness gives local
path connectivity near the frontier. Properness and the upper-tail inclusion
place Fr X in a compact level slab; only finitely many relevant component
connections meet it. Inv1 excludes compact components. Proper bottom/top
deformations and control move paths one level shallower; r_1(gamma) lies in
V_(n-1), with the analogous top construction. This statement is to be proved
for an arbitrary input X, not just the original regular tail.
2. Choose finitely many joining paths with distinct frontier endpoints, interior
outside X, and placement interior or half V / half V-prime. General position
in dimensions five/four should separate the paths and give disjoint open
supports inside a sufficiently large finite band. The union with X is a graph
of spaces with InvUpTo 2 n. Freeze this as the controlled finite-network leaf.
3. Smooth each path relative to its endpoints to an embedded regular arc.
Normalize its parameter interval to the unit disk in R^1; extend smoothly
beyond the two endpoints, staying in the prescribed stratum near the disk.
A relative endpoint modification uses N.regular / N.bottom_regular /
N.top_regular to make the outward radial derivative of rho positive.
Its disk stays in its assigned support. This is the arc-site leaf.
4. Assemble one k=1 handle for each path. Use the accepted handle result's
retract_core, glued to the identity on X, to compare its tail with X union
cores. Both bottom and top are preserved by that retraction. Replacement of
a path by its embedded arc with the same endpoints and stratum preserves
the component graph because the supports are disjoint and open paths avoid X.
Freeze this component-transfer leaf separately. A finite graph attachment to
noncompact old components cannot produce a compact new component.

## Supplier of every HandleSiteR2 field (k=1)
- k := 1; one_le and le_two: arithmetic.
- placement: selected interior, half bottom, or half top; no mixed placement.
- core: the globally smooth extension of the normalized embedded arc.
- smooth: relative smooth approximation and endpoint extension in charts.
- injOn: embedded arc on the closed unit interval; preserved by normalization.
- immersion: regular smooth embedded arc, including its two endpoints.
- in_stratum: relative approximation within the interior or the selected smooth
  four-dimensional boundary stratum; bottom/top inclusion into W is smooth.
- attaching: the two normalized endpoints are the selected points of Fr X.
- side: every other point of the closed disk lies in X-complement.
- transverse: endpoint collar adjustment makes the rho radial derivative >0
  at -1 and +1 (the negative endpoint reverses the tangent direction).
- face_transverse: True definitionally for interior and half placements.
Batch disjointness follows from disjoint assigned open supports containing the
closed cores, and NOT from selecting arbitrary independent approximations.

## Why the two pi0 maps become bijective
The network chooses enough bottom edges so that all bottom points joined in
the augmented ambient tail are joined inside its bottom part; repeat for top.
Every old component meets each boundary end (proper deformation/end argument),
and every added arc meets X at its endpoints, giving surjectivity. Transfer via
retract_core gives the same Joined classes on the actual new tail and strata.
H1I1Components supplies retained_inv1, retained_invUpTo_one, component_clopen,
finite_compact_components, retained_deep, and compact deletion for ORIGINAL
regular tails. These do not by themselves prove the arbitrary-X finite-network
claim or EndComponents; this distinction must remain explicit. retract_core
is a field of HandleResultR2, not already a global pi0-transfer theorem.

## Risks (highest first)
1. Actual relative smoothing/embedding with prescribed frontier endpoints,
   regularity at endpoints, positive rho radial derivative, and stratum control.
   Search existing exact arc suppliers before attempting direct chart proofs.
2. Finite controlled disjoint network for arbitrary neat X, including automatic
   surjectivity from proper end maps and all margin quantifiers.
3. Gluing retract_core to X and proving Joined-class and noncompact-component
   transfer for both boundary strata, including replacement of path images.

## Execution
Prove H1I2Status from the accepted split chain. Probe each module before official
build. Freeze compiled statement definitions with SHA256, prove the actual
i2GeometryW_of_leaves reduction, then attack the three leaves in risk order.
No frozen statement is weakened. Failed official attempts are capped at three
per module. Finish with a throwing allowed-axiom audit and precise open leaves.
