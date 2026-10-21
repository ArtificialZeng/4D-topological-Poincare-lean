# LEAD-015: actual hi1 large-product return

## Proven statements

Namespace: `Poincare4D.NativeRelativeCriticalSwap.NativeBottomLargeProductReturn`.

- `qRegion_lower`: EVERY original qRegion point satisfies `k.middle.hi₁ <= g x`.
  The qCoordinateRegion square inequality, actual Morse chart formula and canonical uB square
  imply this directly. No axis hypothesis is added.
- `large_face_outside`: an actual hi1 qRegion point with original norm product larger than the
  original canonical bound lies outside the actual perturbation carrier.
- `nativeHiFaceLargeProductReturn_of_hit_cover`: the exact frozen raw endpoint from only the two
  named raw first-hit and cover Props as Core inputs.
- `nativeHiFaceLargeProductReturn_holds`: unconditional export. The above Core receives the actually
  compiled original support first-hit and carrier-cover proofs; no geometric certificate is supplied
  as a new raw input.

## Proof of outside-carrier

The compiled native hi1-face theorem supplies the original oriented tube, and the actual product/zeta
identity shows `delta' < norm(zeta x)`. The positive product also forces a nonzero positive q-part.
Original p/q chart disjointness excludes the p support. On the hi1 face, Morse normal form says
`uq^2 = uB^2 + norm(posPart)^2`; since the positive part is nonzero, the q-support inequality
`uq^2 <= uB^2` fails. The exact middle carrier characterization bounds zeta by delta', so it fails too.

## Proof of return

Use the exact supplied-new-flow first-hit theorem. If bottom is reached, return it. Otherwise the first
carrier hit has positive time because the initial point is outside the carrier. Before the hit the old
and supplied new trajectories coincide by native uniqueness. At time zero the old height derivative is
-1 because the initial point is on the actual regular transverse tube. It therefore strictly decreases
at a small positive time, and its global antitonicity yields `g(Phi t x) < hi1` at first hit. The actual
carrier cover gives pClosedBall, middle or qRegion. The last possibility contradicts qRegion_lower.
Thus the endpoint belongs to the original pClosedBall union original middle.

## Identity and source

`Target` aliases `NativeReachBottomLeaves.nativeHiFaceLargeProductReturn`. The exact original W,
height g, D/F, same canonical C/K/G, original q chart, original norm product and bound, actual carrier,
original pClosedBall/middle, and SAME GIVEN perturbed flow Phi are preserved. No Boundaryless instance,
replacement flow conclusion, successful stay or return premise has been introduced.

Port of the large-product arm of reference
`DifferentialGeometry/Topology/Morse/Cancellation/Flow/CancelFlowExit.lean:1124-1172` in
qinz1yang/differential-geometry, pinned fd2f07fba4c6c102ba626c59153ad98da8f0d442, Apache-2.0.
Existing compiled original-W chart and uniqueness APIs replace the reference boundaryless APIs.
LICENSE.referenceApache2 preserves the reference license.

## Honest remaining work

This packet closes one exact reach-bottom leaf. Parent owns full qRegionBottom and final reach-bottom
assembly. It does not itself prove crossing escape, all bottom reach, cancellation, DET, Casson
standardness or the original four-dimensional topological Poincare theorem. No Git commit or remote
push is performed by this worker; author-level compilation is distinct from independent peer acceptance.

## Actual verification

All four current source modules compiled under official Lean 4.35.0, zero warnings.
All 10 owned declarations, including private/generated declarations, pass the std3/safety gate.
`build/AuditNativeBottomLargeProduct-002.json` also validates original frozen declaration module origins
and prints axioms for the Core and unconditional Final. Failed attempts and snapshots preserved.
`HANDOFF.json` records current source hashes and exact receipts.
