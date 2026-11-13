# Cancelling-pair compatibility obstruction

Status BLOCKED at item 1. A concrete local smoothness obstruction stops the
standard cancelling-pair construction. `OnePair.triad` and
`OnePair.triad_boundary` have not been defined. The original
`poincare_4d_topological` remains INCOMPLETE.

## Frozen fields in conflict

The decisive requested field is `OneTriad.three_cells_tangent`, at a point
of the 3-handle's Foot/FreeFace corner whose attachment is in the interior
of the earlier 2-handle's free face. Its incompatibility uses these other
frozen requirements together.

- `OneTriad.two_cells_smooth` and `two_cells_tangent` make the earlier
  characteristic 2-cell a smooth full-rank map in the final X.
- `OneTriad.three_cells_smooth` supplies the smooth last characteristic cell.
- `StandardHandleSmooth.euclidean_smooth` and `euclidean_tangent` fix the
  standard independent disk-product normal directions at the corner.
- `Layer.seam` identifies the 3-foot with its image in the old stage.
- `threeLayer.upper_eq` includes the entire characteristic `FreeFace 3`,
  including its corner, in the final upper face.
- `OneTriad.boundary_eq` and the smooth `upperCollar` put that entire free
  face on a genuine smooth boundary hypersurface of the final X.

The characteristic inclusions and the regular-cut realizations already
have separate maps in R3. This obstruction concerns the characteristic
maps themselves and survives that separation.

## Explicit pair and offending corner

`PLAN.md` gives A, B, X, L, U and both attaching formulas, then a separate
supply line for every field and subfield. These are planned spaces and
maps. Their global quotient, chart and homology constructions were stopped
when the compatibility test succeeded.

In the notation of that plan, set s=p=(1,0,0) in the 3-foot and choose any
b in the unit circle of D^2. Its corner point (s,b) attaches to

    beta^(-1)(cap(b),p) = [2-cell(0,cap(b))].

The first disk coordinate of the 2-cell is 0, so this point is strictly
inside its free face, away from its own Foot/FreeFace corner. The same
formula holds in a neighborhood of this point within the 3-foot. The
function cap extends smoothly for b in an open neighborhood of the unit
circle, since rho=1/2 and its square root stays positive there. The north
hemisphere inverse near p is the projection onto its last two coordinates.
Thus the 3-foot map in this neighborhood is the smooth 2-free-face patch
with coordinates (a,b) mapped to [2-cell(a,cap(b))], with b allowed on
both sides of its unit circle.

## Local contradiction

Use inward normal coordinates u=1-norm(x) and v=1-norm(b) for the two
factors of the 3-handle at the chosen corner. The three remaining
coordinates z are tangential. The 3-foot has u=0 and v>=0. The 3-free
face has v=0 and u>=0. The standard Euclidean-coordinate immersion in
StandardHandleSmooth gives these two distinct tangent hyperplanes.

Choose a smooth final upper-collar chart with nonnegative boundary
coordinate n and n=0 on the upper face. The previous paragraph supplies
a smooth, two-sided old-face patch H(v,z) with H(0)=G(0), where G is a
smooth Euclidean extension of the 3-cell in these coordinates. Because H
maps into X, n(H(v,z)) is nonnegative near 0. At the corner its value is
zero. Fermat's theorem gives d(n composed with H)=0.

The seam equation gives G(0,v,z)=H(v,z) for v>=0. Uniqueness of the
one-sided derivative then kills d(n composed with G) on all four foot
directions. The full-free-face equation gives n(G(u,0,z))=0 for u>=0.
It kills the remaining inward u direction. The five directions span the
handle tangent space. Consequently the image of dG lies in ker(dn), a
four-dimensional hyperplane. Its derivative cannot be injective.
This contradicts `three_cells_tangent` at this actual corner.

For a general geometrically cancelling pair, an algebraically dual belt
sphere forces the same kind of corner encounter. If the boundary of the
3-foot tube avoided the connected interior of the 2-free face, that entire
interior would lie inside the tube because it contains the belt/core
intersection. The belt sphere would then be a cycle in S^2 × D^2. Its
intersection with the framed core is zero, contradicting the cancelling
intersection number ±1. This generalization is a written geometric
argument. Its intersection-homology and chart passage have not been
formalized here.

## Exact kernel-checked scope

`LocalCornerObstruction.lean` proves
`CornerObstruction.no_immersed_last_handle_corner`. Its explicit hypotheses
are smooth Euclidean germs G:R^5->R^5 and H:R^4->R^5 at 0, their seam
value, a locally nonnegative old normal coordinate with value zero, the
free-face ray equation, and the four one-sided foot-ray equations. The
conclusion is that the derivative of G is noninjective. The proof uses
Fermat's theorem, uniqueness of derivatives on [0,infinity), and finite
dimensional linear algebra. It does not assume the rank conclusion.
Probe 008 passes with no warnings. The official build also passes.

`CornerModel.lean` verifies the concrete polynomial map

    G(u,v,z) = (u*v,u-v,z),    H(v,z) = (0,-v,z).

It is differentiable on R^5 and injective on the quadrant u>=0,v>=0.
Its first coordinate is nonnegative there. It obeys the foot equation
and the full-free-face equation. Its derivative at the corner is
noninjective, proved by applying the general obstruction theorem.
This example establishes that the local seam/face hypotheses are
simultaneously realizable with a singular corner derivative.

The same module proves `full_free_face_forced_boundary` directly from
an arbitrary frozen `OneTriad` and `full_free_face_forced_normal_zero`
from its actual upper collar. These are consequences of the exact
contract fields used above.

The passage from an arbitrary manifold-valued characteristic map to
these Euclidean germ hypotheses is explained above. It has not been
packaged as a Lean theorem deriving False from a complete OneTriad
record. The delivered formal result is the local obstruction and the
explicit injective corner model. No global nonexistence theorem for all
OneTriad records, global cancelling-pair instance, homology basis, or
1-by-1 boundary theorem is claimed.

## Evidence

The frozen target SHA-256 remains
`e25817ffb0f7a35e430a1464265488115e0b48ec4447e015e59172b76ea1c249`.
Its source, snapshot and object match its original official receipt.
The imported Instances and InstanceOnePair sources, snapshots and
objects also match their original exit-0 receipts. They were read-only.

| Module | Official receipt | Exit |
|---|---|---|
| LocalCornerObstruction | build/LocalCornerObstruction-001.json | 0 |
| CornerModel | build/CornerModel-001.json | 0 |
| AuditCorner | build/AuditCorner-001.json | 0 |

The throwing audit checks the exact local obstruction and model theorem
types, every owned declaration including private/generated names, safe
status, absence of owned axioms, and the standard three-axiom boundary.
Its explicit constant-closure traversal checks lookup before using the
visited cache, and throws on unknown constants. It traverses types,
bodies, inductive families, constructors and recursor rules. The audit
of the requested triad anchors is unavailable because construction stopped
at the field obstruction. The audit explicitly checks that those names
have not been introduced.

All failed probes are retained and counted in HANDOFF.md. No strike limit
was reached. No environment changes, frozen-source edits, Git state
changes, network, installations or sub-agents were used. All writes stayed
within the assigned scope. FILES.sha256 records the final fingerprints.

The official audit passed over 23 owned declarations (9 in
LocalCornerObstruction and 14 in CornerModel), with zero declarations in
the audit module and 36,994 constants in its checked closure. Its axiom
set is exactly propext, Classical.choice and Quot.sound. All three current
source/snapshot/log/object/environment bindings match their exit-0 receipts.
