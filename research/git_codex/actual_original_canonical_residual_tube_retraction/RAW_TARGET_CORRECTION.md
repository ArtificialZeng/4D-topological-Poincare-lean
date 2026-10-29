# Exact first-target parsing correction, 2026-10-29

Immutable V1 freeze eecc574f7 is mathematically FALSE. Lean parses its
`outerProjection outer z + ∑ i,holeProjection P i z-z` as the sum of projections,
followed by ONE outside subtraction. Already for Empty holes and the unit disk,
the required fixed point1 is mapped to0. `PlanarTargetV1Defect.old_planar_target_false`
actually proves the negation of that raw target on official Lean4.35/std3.
No V1 producer was accepted; failed Geometry001–003 receipts remain intact.

The separately named V2 radialRetractionV2 uses literal parentheses around EACH
summand `(holeProjection P i z-z)`. PlanarStrongCollarV2 retains EVERY V1 field,
changing only that incorrect literal formula; same positivity, empty-index,
caller-open containment, continuity and ALL-time pointwise-fixed homotopy.
It imports immutable V1 common geometric definitions; there is no module/provider
shadowing or deletion. The original mathematical contract is unchanged.

V2 first-target source is frozen BEFORE compiling its producer. This remains
FIRST generic PLANAR target only; the other three intended original tube/adapter/
terminal contracts are still pending and the full original task is UNPROVED.
