# Native ratio traces: proved handoff

Import `RawRatioTraceConsumers` for the full original statements and unconditional
scalar consumer. Import `LiteralRatioScalarConsumer` for both quotient coordinates
expanded literally. New proof namespace:
`Poincare4D.ActualNativeBoundaryRatioTraces`.

* `relativeGeometryPatchDiskTarget_holds` — BOTH frozen original geometry and
  PatchDisk objects; no desired derivative input.
* `nativeRatioTraceTarget_holds` — complete frozen original trace statement.
* `nativeRatioTraceTarget_expanded` — every original pointwise clause visible.
* `actual_native_ratio_scalar_excision` — actual trace and root scalar proofs
  supplied internally; literal rho and minus radial-perimeter winding equation.
* `actual_native_ratio_scalar_literal` — same conclusion with numerator AND
  denominator actual coordinate/quotient formulas expanded.
* `gluing_side_germ`, `gluing_side_derivative` — actual open side germ and exact
  tangent-base-transported derivative agreement, including vertices.

The target source retains namespace ActualNativeRatioTraceSpec and is byte-for-byte
unchanged. GeometryPatchDisk theorem constructs a PatchDisk from G's OPEN equality;
it does not assume the desired derivative. ell/rho are the defined exact
nativeBottomRatio/nativeFrontierRatio, not arbitrary homotopic replacements.

CP1 ALL36, CP2 ALL69, CP3 ALL76; official4.35/std3/safety, current accepted warnings0.
See REPORT.md for provenance, exact real-scaling argument and honest remaining DAG.
C1 matching, C2 production of G/ledger, root full Euler assembly and the original
theorem are outside this packet. No Git/model/foreign writes. Root commits after
this writer exits; no automatic successor or new dispatch is created.
