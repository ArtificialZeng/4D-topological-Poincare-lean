# Native carrier cover: exact consumer adapter

## Unconditional Final update

`NativeBottomCarrierCoverFinal.nativeCarrierCover_holds` now proves the exact
original frozen `NativeReachBottomLeaves.nativeCarrierCover` WITHOUT extra inputs.
The pointwise DS203 input is discharged by the actually compiled Codex root
recovery theorem `NativeTubeHighQPositiveRecovery.nativeTubeHighQPositiveTarget_holds`
(Main003 exit0, source pin and actual receipt in PROVENANCE.json).
`NativeBottomCarrierCoverFinal.exact_raw_unconditional_carrier_cover` prints the
full unchanged raw consumer. The earlier conditional Core and its evidence
remain intact; original historical receipt is preserved as RECEIPT_CORE.json.
Current evidence is RECEIPT.json and AuditNativeBottomCarrierCoverFinal-001.
This closes only the carrier-cover leaf, not bottom reach or original Poincare.

## Earlier conditional Core record (preserved)

Status: author-compiled CONDITIONAL Core. The original frozen `nativeCarrierCover`
remains conditional on the single named DS203 pointwise high-tube inclusion.
It is not counted as an unconditionally closed bottom-reach leaf.

## Proved declarations

- `Poincare4D.NativeRelativeCriticalSwap.NativeBottomCarrierCoverCore.nativeCarrierCover_of_tubeHigh`
  takes precisely `NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget`
  and concludes the unchanged `NativeReachBottomLeaves.nativeCarrierCover`.
- `...NativeBottomCarrierCoverCore.nativeCarrierCoverTarget_of_tubeHigh`
  exposes that same result through the frozen definitionally equal Target.
- `...NativeBottomCarrierCoverConsumer.exact_raw_carrier_cover`
  explicitly spells out the original raw D/F/hg/hp/hq/epsilon/chart/gap/C/K/G/Phi
  quantifiers, then the same original `k.carrier` subset of
  `(pClosedBall C ∪ middle C K hg hε hchart hlt) ∪ qRegion C K hg hε hchart hlt`.

The already proved supplier is
`NativeQSideBottomCore.nativeSupportCasesTarget_of_tubeHigh` in LEAD008's
`NativeQSideSupport.lean`. Its conclusion is the SAME regions expressed as
`pBall ∨ (middle ∨ qRegion)`. This adapter only re-associates the union;
no geometry or flow estimate was reimplemented.

All spaces remain the original capped W, original charts and native constants,
and the given Phi satisfying the original field ODE. No Boundaryless instance,
replacement manifold, or hidden successful-trajectory certificate is introduced.

## Dependencies and remaining work

Reference: `CancelFlowQ2.mem_perturbationSupportRegion_cases` (line707),
with high-middle inclusion `closedFlowTube_high_subset_qPositiveRegion` (line644).
LEAD008 already proved support cases conditional on DS203; this packet consumes it.
The parent can consume the exact Core immediately, then discharge its single input
once DS203 actually compiles and passes its required gate. At the time of this
packet's creation DS203 Main001 timed out and there was no passing Main002 receipt.
No DS203 theorem is assumed proved here.

The parent owns `NativeReachBottomLeaves`/bottom assembly. This packet edits neither.
No Git actions, other worktree writes, model calls or library rebuilds occurred.

## Reproduction

Run `python3 environment/build.py MODULE` inside this packet for, in order,
`NativeBottomCarrierCoverTarget`, `NativeBottomCarrierCoverCore`,
`NativeBottomCarrierCoverConsumer`, and `AuditNativeBottomCarrierCover`.
The official Lean4.35 path and existing read-only object paths are recorded in
`environment/environment.json`; each attempt snapshots its source and records
compiler command, log, source/object hashes and exit status in `build/`.
Failed attempts are preserved automatically. No clean build of old libraries is claimed.

The final receipt is `RECEIPT.json`. Its passing final audit explicitly checks all
owned imported declarations (including private/generated), std3 axiom closure,
unsafe/partial/implementedBy rejection, existing supplier module identity, and
prints the exact raw consumer type and relevant axiom lists.
