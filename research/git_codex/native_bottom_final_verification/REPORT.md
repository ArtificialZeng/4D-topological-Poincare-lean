# LEAD-015 final exact-consumer verification

## Scope

This is an AUTHOR-level Lean kernel / transitive axiom / declaration-origin verification of the original
native cancellation-function endpoint. It does not certify the full Freedman 4D Poincare theorem,
its global semantic correspondence, or peer acceptance. A separate semantic reviewer owns that gate.

## Exact raw consumers

`NativeBottomExpandedConsumers` contains three explicit theorem statements:

- `expanded_native_reach_bottom`;
- `expanded_native_reach_top`;
- `expanded_native_cancel_modification`.

Each entire quantifier body is copied VERBATIM from the original
`native_cancel_modification/source/NativeCancelModificationTarget.lean`, with only the surrounding
`def rawTarget : Prop :=` changed into `theorem expanded_consumer : ... := actual_proof`.
The unmodified bodies and SHA-256 hashes are retained in `pins/RAW_BODIES.json`.
Actual Lean elaboration checks the expanded statement against the original imported parent Final.

Thus original P/U/g/a/b, p/q, D/F, Morse chart assumptions, canonical cone C, constants K, original
`NativeGood`, and the SAME GIVEN integral flow Phi remain exactly as frozen. No successful exit,
trajectory, crossing, high-tube, bottom or top certificate is a new premise. There is no Boundaryless
premise on W and no replacement W or Phi in the statement.

The original raw assumptions themselves REMAIN quantified: this packet does not remove the original
canonical cone / constants / NativeGood data, nor change their definitions. It proves the original
conditional geometric theorem for every such datum without any extra open-leaf assumptions.

## Parent proof being consumed

Parent `NativeBottomFinal-004.json` records actual successful compilation of all three endpoint
exports. Its source and receipt are snapshotted under `pins/`, together with the two imported parent
adapter modules and original targets. We do not rebuild any dependency or alter parent sources.

The final parent assembly discharges the crossing/high-tube/axial-middle/p-ball/q-region/large-product/
carrier-cover/support-hit leaves using actual imported producers, then consumes the already proved
bottom-to-top and bottom-to-modification constructions.

## Verification method

Official Lean 4.35.0 compiles the expanded consumers. One separate imported-command audit enumerates
exactly four MATHEMATICAL modules by origin: `NativeBottomQAdapters`, `NativeBottomCrossingAdapters`,
`NativeBottomFinal`, and `NativeBottomExpandedConsumers`. It includes private and generated declarations.
For each, it forbids custom axiom / unsafe / partial / implementedBy declarations and transitively
collects all axiom dependencies, allowing only `propext`, `Classical.choice`, `Quot.sound`.
It does not census or recompile the full reference library.

The same gate checks imported-module origins for all three original frozen raw targets, original
ModifiedWithin/MorseStrip, Good/parameters, field/carrier, and actual parent endpoint theorems.
`#print axioms` is independently emitted for all three expanded consumers and their full types are
printed with `#check @...`. Compile attempts have a 900-second bound, retaining all logs and snapshots.

## Honest limits

A successful result here establishes precisely the expanded original local cancellation-function
contracts. It does not establish Casson handle standardness, the Disk Embedding Theorem, Whitney
moves, 2/3 handle cancellation or the ultimate original topological Poincare theorem. In particular,
these raw targets express original ModifiedWithin/MorseStrip/no-interior-critical-point behavior;
no stronger relative fixation of physical-end points inside the open height strip is silently added.
No independent mathematical semantic acceptance or public/private push is claimed.

## Reproduction

From the codex-desk worktree, run the two owned environment/build.py invocations for
NativeBottomExpandedConsumers and AuditNativeBottomFinal. Inherited objects and original sources stay
read-only. Detailed current byte pins and successful receipt paths appear in VERIFICATION.json after
completion. Parent handles Git commits and integration; this worker performs no Git mutation or model calls.

## Actual final results

PASS, official Lean 4.35.0. Expanded consumers001 and Audit001 both exit0 with zero warnings.
Exact census: QAdapters4 + CrossingAdapters3 + Final4 + ExpandedConsumers4 = **15 declarations**,
including private/generated declarations. All transitive axiom sets are standard three axioms only.
All 12 imported original-definition/parent declaration origins match. Original source/body pins and
parent Main004/current olean hashes match their successful compiler receipts.
No dependency recompilation or Git mutation occurred. See VERIFICATION.json for exact evidence.
