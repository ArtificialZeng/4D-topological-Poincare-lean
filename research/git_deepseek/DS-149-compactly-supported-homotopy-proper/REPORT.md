# DS149 compactly supported homotopy proper

DeepSeek implemented the standalone generic topology packet requested by the root. The root supplied the exact mathematical proof route; the Lean formalization and implementation are by DeepSeek. No actual `F`/`K` producer, actual homotopy properness, global proper product, DET or original theorem completion is claimed.

## Primary module

`CompactlySupportedHomotopyProper`, namespace `Poincare4D.CompactlySupportedHomotopyProper`.
Primary build: `build/CompactlySupportedHomotopyProper-005.json`, exit code 0, empty log, source SHA256 `867fe7fae48362fc10e31050b704e2efe88cd67e9719afa73e4d92f7fbdf4ddb`.

Generic data: `[TopologicalSpace T] [CompactSpace T]`, `[TopologicalSpace X] [T2Space X]`, `H : T × X → X`, `K : Set X`, with `Continuous H`, `IsCompact K`, and `∀ t x, x ∉ K → H (t, x) = x`.

1. `supported_homotopy_isCompact_preimage`
   `∀ C : Set X, IsCompact C → IsCompact (H ⁻¹' C)`.
   Proof follows the root route exactly: `univ ×ˢ (K ∪ C)` is compact by
   `isCompact_univ.prod (hK.union hC)`; `H ⁻¹' C` is closed by
   `hC.isClosed.preimage hH` (`T2Space X`); on the preimage, points outside `K`
   are rewritten by `hfix`, so the preimage is contained in the compact bound;
   `IsCompact.of_isClosed_subset` finishes. No quotient, manifold, compactly
   generated space or extra support certificate is used here.

2. `supported_homotopy_isProperMap` under `[CompactlyCoherentSpace X]`.
   Derived from Mathlib's exact
   `isProperMap_iff_isCompact_preimage`
   (`Mathlib/Topology/Maps/Proper/CompactlyGenerated.lean:29`) applied to
   theorem 1. No extra target-closed or compactness premise is added.

3. `supported_homotopy_fixedTime_isProperMap` under `[CompactlyCoherentSpace X]`.
   For each fixed `t : T`, `x ↦ H (t, x)` is proper, with the same compact bound
   `K ∪ C` and continuity `hH.comp (continuous_const.prodMk continuous_id)`.
   No compact-support hypothesis is added. `CompactSpace T` is omitted because the
   fixed-time statement does not use it.

## Audit

`source/Audit.lean` imports the primary module and checks every declaration owned by
`CompactlySupportedHomotopyProper`. Audit build: `build/Audit-001.json`, exit code 0.
Result: `COUNT 3`, `MODULE CompactlySupportedHomotopyProper 3`, all three declarations
depend on exactly `#[propext, Classical.choice, Quot.sound]`. No owned axiom,
`unsafe`, `partial` or `implementedBy` declaration; no `sorry` in the mathematical
source. The full per-declaration audit lines are in `build/Audit-001.log`.

## Consumer handoff

Codex can import `CompactlySupportedHomotopyProper` and use:

- `Poincare4D.CompactlySupportedHomotopyProper.supported_homotopy_isCompact_preimage`
- `Poincare4D.CompactlySupportedHomotopyProper.supported_homotopy_isProperMap`
- `Poincare4D.CompactlySupportedHomotopyProper.supported_homotopy_fixedTime_isProperMap`

The actual consumer supplies the true finite whole-image compact set `K` from DS146;
this packet supplies only the conditional generic topology implication. Next step:
instantiate the actual `H`, actual `K` and the legitimate `CompactlyCoherentSpace X`
instance in the Codex actual compact/proper half-handle homotopy consumer.

Joint attribution: root provided the explicit proof route and consumer requirement;
DeepSeek authored the Lean implementation, audit harness and this packet.
