# Actual finite outer corner: regular piecewise-smooth coordinates

Author proof, frozen Target/Raw `6df9a3e55` unchanged. The primary theorem is
`Poincare4D.ActualFiniteOuterCornerPS.finiteOuterCornerTarget_holds`.
`every_original_outer_rim_point` additionally supplies phase centers for EVERY actual rim point.

## Exact result and consumer

For every original finite kink count n and sign family, the SAME
FiniteKinkPlumbing.Space sign has an actual open embedding from an open subset of
HalfPlane x R². Its representative is the original outside inclusion, with exact physical
complex coordinates, original outerRadius n and normalRadius. Height zero is equivalent
to membership in the actual physical boundary. The source origin maps to the prescribed
original outerMark point; all original rim points occur as such centers.

The source is covered by the two halves x≤0 and x≥0 (pieces_cover). On each half,
the physical map equals an explicitly supplied globally smooth extension. Its real
derivative is injective at EVERY point of that half in the full chart domain, including
height-zero points and x=0. No successful chart, rank or framing hypothesis is assumed.

This supplies the original outer-rim part of B1/B2 in Claude's marked-smooth-compatibility
specification. Literature consumers: Freedman 1982 p379 piecewise smooth mapping cylinder,
p389 general position. It replaces no original space, attaching map or radius. It constructs
an additional regular piecewise chart instead of treating the previous square-root corner
flattening as smooth.

## Construction

CornerPLCoordinates replaces quadrant deficits (a,b) by (a-b,min(a,b)); its inverse is
(h+max(x,0),h+max(-x,0)). Both inverse identities and continuity are proved. The resulting
source is homeomorphic to the original radial/angle window. FiniteOuterCornerGeometry
composes that equivalence with the original radial windows and the genuinely open outside
quotient chart; it proves exact physical representatives, boundary iff and center marking.

CornerPolarRank proves a generic radial-phase derivative kernel calculation and uses it
to recover all four real coordinates for two nonzero radii. CornerExtensionRank supplies
an explicit affine inverse for each half, proves its derivative injective, supplies the
original positive radii throughout the chart domain and applies the chain rule. Main
assembles the unchanged target and obtains every phase center from the existing circle
surjectivity/radiusWindow theorem.

## Verification

Official Lean 4.35.0: eight final modules, zero warnings. ALL90 owned declarations,
private0/generated31, union dependency closure31075, only propext/Classical.choice/Quot.sound.
The gate rejects owned axioms/unsafe/partial/implementedBy and nonstandard transitive
axioms/unsafe dependencies. Three final #print axioms queries and the exact raw consumer
compiled. VERIFICATION.json pins successful source/object/log/environment receipts.
Failed attempts are preserved. Dependencies reused; no whole-library rebuild or independent
whole-chain semantic certification is claimed.

## Remaining obligations

This is ONE original boundary chart family. It does not prove the whole finite/Stage
piecewise-smooth atlas, transition compatibility, corner rounding or specified Kirby zero
framing. In particular piecewise regularity does not assert differentiability across x=0.
Actual Casson moves/geometric duals, controlled six-stage reembedding, infinite Casson
standardness/design/shrinking, prescribed embedded Whitney disks/DET, unconditional actual
2/3 handle cancellation and the SAME-W proper product remain open. Original 4D topological
Poincare is incomplete. No overall completion percentage follows from this scoped result.
