# LEAD-015 retained same-radius p-ball endpoint

AUTHOR-COMPILED CANDIDATE; independent milestone review and integration pending.
The full Freedman 4D theorem and nativeReachBottomTarget are NOT proved by this packet.

## Exact theorem

`Poincare4D.NativeRelativeCriticalSwap.PBallEndpoint.nativePClosedBallAxialMiddle_holds`
proves the existing frozen
`Poincare4D.NativeRelativeCriticalSwap.NativeReachBottomLeaves.nativePClosedBallAxialMiddle`.
`NativePBallEndpointConsumer.exact_frozen_raw_consumer` refers directly to that
original raw proposition. The local target is a definitional alias; the
consumer proves its equality to the imported target by `rfl`.

The stronger `PBallEndpoint.nativePClosedBallAxialMiddle_with_stay` also retains
`∀ s ∈ Icc 0 t, Φ s x ∈ pClosedBall C`.
There are no new endpoint, trajectory, radius-success or stay certificates in
the raw assumptions. The original `NativeGood C K ...` remains unchanged.
No BoundarylessManifold assumption is introduced on the original capped W.

## Mathematical content

Reference: differential-geometry `CancelFlow.lean:2127–2160`, whole p closed
ball -> actual middle at lo₂. This packet exposes the axial endpoint already
available in the intermediate annulus-stage closed stay. It does not redo
trajectory geometry.

1. Invoke `PFirstAxialEntry.nativePFirstAxialEntryTarget_holds` once, before
   choosing x. Its one radius ρs supplies ALL four `radiusControls`: ρA≤ρs,
   ρs<ρB, ψp≥9/10 on its closed ball, and angular reversal weight≤1/10.
2. Use that SAME radius in the existing annulus-to-middle supplier.
3. Decompose each literal original p closed-ball point into inner angular
   region or axial annulus using the existing equality.
4. In the inner case compose first-entry time t₁ and annulus exit time t₂ via
   the SAME supplied Φ and `Flow.map_add`. Obtain final axial membership by
   evaluating the second closed annulus stay at its endpoint t₂.
5. Join the two existing stays by splitting s≤t₁ versus t₁<s; in the latter
   case use s−t₁ and the original annulus⊆closedBall inclusion.
6. The direct annulus case uses the same supplier and its endpoint stay.

This proves both the existing exact leaf and its useful stronger closed-stay
version. It does not prove crossing finite exit, generic crossing bottom,
q-negative bottom or eventual nativeReachBottomTarget.

## Existing producers actually consumed

- LEAD-001 pBall-middle assembly: parent-provided commit `7edd24b96c04343331b560a74b210e58772e0b8d`.
- `PFirstAxialEntry.nativePFirstAxialEntryTarget_holds` from the actual
  native_cancel_p_first_axial_entry object root (26781b71 family).
- `PAnnulusMiddleEntry.nativePAxialAnnulusReachMiddleTarget_holds` from actual
  native_cancel_p_annulus_middle_entry_recovery (10101b38d family).
- Original chart definitions and frozen raw leaf imported without edits from
  native_cancel_modification/objects and NativeReachBottomLeaves.lean.

Every new proof uses `CappedCylinder (U : Set P)`, `fiveModel`, the original
C/K/G, and the supplied flow integral curves of `GoodCancelConsts.parameters`.

## Reproduction

From this directory run, in order:

```sh
python3 environment/build.py NativePBallEndpointTarget
python3 environment/build.py NativePBallEndpoint
python3 environment/build.py NativePBallEndpointConsumer
python3 environment/build.py AuditPBallEndpoint
python3 environment/verify.py
```

The inherited dependency object roots are read-only. Only this scope receives
sources, objects, per-attempt snapshots, logs, and receipts. Official Lean
4.35.0 is the compiler pinned in environment/environment.json.
All actual attempts, including failures if any, are retained. Receipt paths
and final source byte hashes are recorded in FINAL_VERIFICATION.json.
No Git operation, other model invocation or write outside this scope was made
by the LEAD-015 worker. Parent owns committing and assembly.
