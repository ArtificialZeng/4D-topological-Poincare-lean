# LEAD-015 support hit leaf

## Closed exact obligation

`Poincare4D.NativeRelativeCriticalSwap.NativeBottomSupportHit.nativeHitCarrierOrBottom_holds`
proves the previously frozen `NativeReachBottomLeaves.nativeHitCarrierOrBottom` on the original
`CappedCylinder`, with its original field parameters and the SAME GIVEN `Φ`.
There are no new successful exit / stay / compactness / boundaryless premises.
The frozen `NativeGood` hypothesis is retained exactly; the proof does not need to unpack it.

## Proof and exact consumers

1. `oldFlow` packages the existing `RelativeGradientFlow.flow` as a topological flow without changing
its trajectories. Smoothness supplies continuity and its actual flow law supplies the group law.
2. `p_mem_interior_carrier` and `q_mem_interior_carrier` use the literal strict p/q support inequalities.
Their sets are open in the SAME Morse chart. Chart-source intersection ensures the image is open.
The origin satisfies all strict inequalities because the existing canonical radii and delta are positive.
3. Let C0 be the compact original height slab minus the interior of the actual carrier. The old field
has strictly negative height derivative on C0: the only critical points p,q lie in the carrier interior.
4. Apply the existing compact Lyapunov theorem to the old flow with L1=g, Z=empty and L2=0.
It exits C0 in finite forward time. Old height antitonicity excludes escape above b, so the trajectory
has met the carrier or height <= a.
5. Take its FIRST hit of the closed set `carrier union {g <= a}`. Up to that time the old curve avoids
the carrier. The actual old and perturbed fields agree on its OPEN complement.
6. Native (boundary-compatible) integral-curve uniqueness equates the old trajectory to the supplied
new flow on the whole CLOSED first-hit interval, including its endpoint. Transfer hit and avoidance.

This avoids assuming that field equality on the complement of the carrier extends to the complement
of its interior. No new theorem of that stronger shape was needed.

## Raw dependency identity

Target aliases the existing frozen Prop rather than redeclaring a weaker statement. The audit checks
its imported module origin. Raw P/U/g/a/b, D/F/C/K/Φ are preserved. No new manifold or replacement flow
appears in the exported target. `oldFlow` is internal to the proof and is identified literally with F.flow.

## Sources

Reference library: DifferentialGeometry/Topology/Morse/Cancellation/Flow/CancelFlowP.lean:178-213,
`exists_hit_perturbationSupportRegion_or_bottom`; strict support neighborhoods are adapted from lines
25-93. The native proof changes the compact-exit step to the old flow, then transports the first-hit
segment by the already compiled native uniqueness theorem, eliminating any Boundaryless demand.
Reference project qinz1yang/differential-geometry, pinned commit fd2f07fba4c6c102ba626c59153ad98da8f0d442,
Apache-2.0. Existing project attribution is retained; license text copied to LICENSE.referenceApache2.

## Honest scope

This ONE raw reach-bottom DAG leaf is closed. Full `nativeReachBottomTarget`, cancellation, Whitney
moves, Casson/DET and the original topological Poincare theorem are not proved by this packet.
No Git commit, integration, remote push or independent peer acceptance has been performed by this worker.
Parent handles commits and exact assembly consumption.

## Actual verification

All five source modules compiled with the official Lean 4.35.0 toolchain, zero warnings.
All 14 owned declarations (including private/generated) passed std3/safety.
`build/BottomSupportGateAcceptance-003.json` records exact imported declaration origins.
The audit-command-only module defines zero persisted declarations; this is explicitly recorded.
All failed compiler/gate attempts, original snapshots and logs are preserved.
See `HANDOFF.json` for current byte hashes and exact successful receipts.
