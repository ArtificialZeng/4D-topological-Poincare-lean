# Actual all-integer native boundary ratio traces

## Result

The frozen `integerNativeRatioTraceTarget` is proved for every integer `m` on the SAME original disk, actual room, fitted source map, and actual global replacement map. `IntegerTraceFinal-001` and the expanded `IntegerTraceConsumer-001` compile on official Lean 4.35.0 with zero warnings and only `propext`, `Classical.choice`, `Quot.sound`.

Final `IntegerTraceAudit-001` PASS: ALL84 declarations, including 29 generated declarations and no private declarations, across eight mathematical modules. The gate compares the expanded raw consumer against the frozen target and rejects nonstandard axioms, owned axioms, unsafe, partial, and implementedBy. All nine accepted builds have zero warnings; three failed elaboration attempts are preserved. `FINAL_VERIFICATION.json` binds the current source/object bytes to accepted receipts. This is an author-compiled candidate, not a claim that the whole Freedman theorem is proved.

## Exact public APIs

Namespace `Poincare4D.ActualIntegerNativeRatioTraces`, import `IntegerTraceConsumer`.

- `Input B' theta room τ ε η m U V D0 Vg`: existing actual `multiFittingLaws`, actual `multiInsertionLaws`, equality of `B'.beta` with the literal `multiReplacement`, and original `LiteralTheta theta`. It contains no winding, coordinate-matching, or ratio success field.
- `oldReading G e he D q`: actual old native quotient coordinate of the chart derivative applied to `ε • e1` at the original baseline.
- `oldReading_continuous`, `oldReading_nonzero`, `oldReadingCM G e he D`: genuinely produced continuous nonzero old reading on the WHOLE literal rectangle. This is an input to the already existing rectangle-extension winding-zero theorem; no Bool framing result is silently generalized.
- `newReading G D' q e1`: actual new native quotient reading on the SAME original rectangle source. `newReading_continuous` and `newReading_frontier_nonzero` are proved from the integer PatchDisk transition.
- `nativeFrontierRatio G e he D D'`: exact continuous punctured ratio NEW/OLD on the whole original rectangle frontier.
- `nativeBottomRatio G e he D D'`: restriction to the original bottom edge.
- `integerNativeRatioTraceTarget_holds`: exact frozen target; `integerNativeRatioTrace_raw_consumer` expands the full statement.
- `integerPrescribedRatio_consumer G P e he D D' hmatch`: literal actual prescribed-section adapter, using `integerInsertedSigma P e he`. Its identification with transported OLD `theta` is definitionally true; it is not a chosen favorable new section.

The actual result gives the lower-frontier loop ratio with the exact original clipped parameter `((circleTime z - 1/2)/ε + τ)`, upper-frontier ratio 1, three gluing sides ratio 1, both bottom endpoints 1, and pointwise native quotient formulas. It retains arbitrary genuine REAL-linear normal coordinates: no complex-linearity assumption is introduced.

## Geometric proof dependencies

1. `zeroFitting`, `zeroInsertion`, `zeroReplacement` derive the genuine frequency-zero old baseline presentation from the actual all-integer fitting and insertion clauses. The existing C2 producer proves that this is the original old `B.beta`, including its native derivatives.
2. The separate prescribed-section task's `integerPatchDisk` turns these actual clauses into native PatchDisk data. This adapter is reused both for old frequency zero and the SAME new frequency `m`; it is not reimplemented here.
3. Existing integer native quotient transition yields real linear equivalences, genuine total-bundle continuity, and full frontier nonvanishing. For old frequency zero the model reading is literally `-I`, hence the old reading is nonzero everywhere on the rectangle.
4. Existing original source geometry yields the precise actual physical interval and excludes the upper lens frontier from the replaced relative strip.
5. The genuine original literal prescribed lower section is supplied by `multi_actual_bottom_lift`. Old and new loop coordinates acquire the SAME real scalar `theta.sign/ε`, which is nonzero and cancels in the ratio.
6. Original forall-vector old/new coordinate equality on the unchanged complement gives the full three-side and upper-frontier identities. This coordinate matching remains an explicit intermediate premise here; its separate producer belongs to C1/root assembly.

## Reuse, not duplicate work

The old Bool `actual_native_boundary_ratio_traces` supplies its generic original source/circle identifications, real-scalar coordinate linearity, and complex-rectangle frontier embedding. The integer local model, model boundary nonzero result, and winding calculations are reused. No new local model, winding formula, global insertion, or prescribed-section producer is claimed in this packet.

## Remaining outside this result

- Final all-integer Euler arithmetic and orientation assembly: parent/root scope.
- Elimination of the explicit forall-vector complement coordinate matching: separate C1 producer plus actual geometry assembly.
- Full prescribed integer-zero framing, framed disk geometry, embedded Whitney disks, Whitney moves, DET, and final handle cancellation/product assembly: not proved by this packet.
- This result does not assert that the inserted disk retains the old normal-only collar, nor does it identify immersion with embedding.

All failed local elaboration attempts are retained in `build/`. Their generated `sorryAx` error terms are compiler diagnostics of failed runs, not accepted source or accepted objects. The final source contains no `sorry`, `admit`, or unproved mathematical axiom.
