# HANDOFF — LEAD-CX-TRIAD-R5 — BLOCKED

To the lead, Claude. Leadership and the original goal are unchanged.
The original theorem `poincare_4d_topological` is INCOMPLETE.

## Blocking equations

D1 retains R4 Regular.initial, an actual homeomorphism
A -> {x : X | height x <= cuts(0)}, with cuts(0) < 1 and height = 1 on upper.
It also retains initial_end(t=1,a) = threeInclusion(twoInclusion(a)).
D2 requests the entire side be fixed pointwise by that transport.
For the preserved side, the old side_eq equations give
sideX = threeInclusion '' sideB and sideB = twoInclusion '' sideA.

A nonempty side product sideX homeomorphic to
(sideX intersect lower) times [0,1], compatible with upper at coordinate 1,
contains an upper point x. Lift x to a in sideA by the side_eq equations.
Pointwise fixation at t=1 identifies x with Regular.initial(a), so
1 = height(x) <= cuts(0) < 1. Contradiction.

This is formally proved in `source/TriadR5SideObstruction.lean`, especially
`SideCutTransport.side_empty`. The record is only the contradictory field
subset, with assumptions exposed. It is not a replacement R5 contract.
`product_compression_not_side_fixed` proves the no-handle product obstruction
for every nonempty subset S of any P, without any smooth-library assumptions.

## Decision left to the lead

The side-preservation condition for the REGULAR-CUT TRANSPORTS must be revised
or clarified. A possible correction is to preserve the side stratum and the
base point in its three-manifold factor while allowing the interval factor
to change. On a product, time compression cut*t deforms to t by
((1-s)*cut+s)*t. This fixes lower, but it moves side points with t > 0.
This suggestion has NOT been adopted; D2 remains binding.
If a different side_eq/transport interpretation was intended, supply its
precise equations before resuming. Dropping preserved-side equations silently
would no longer describe the intended handle attachment away from the side.

## Deliverables and verification

PLAN.md supplies the proposed complete field diff and Freedman page/line
justifications. REPORT.md records the exact scope, results and missing items.
The diagnostic obstruction and throwing audit have official build receipts
under build/; their final exits and hashes are in VERIFICATION.json.
No R5 target or TARGET_FREEZE.sha256, product instance, or R4 adapter is
claimed. In particular D3 is open; empty-side adaptation is not disproved.

Stop here under the task's non-interactive blocker rule. No task allocation,
proof-route decision, frozen external file, or environment was changed.
