# Original interval-regular Whitney corner pieces

## Exact result

`Poincare4D.RawIntervalCorner.rawIntervalCornerTarget_holds` proves the frozen target:
for the unchanged `A : Poincare4D.WholeWhitneyCollar.TubeArcData O T Q S a b`,
produce both original `CornerPiece` records, using `A.arcs.leftExtension` and
`A.arcs.rightExtension` at zero and their original `1-t` reversals at one.
There are **no** additional all-real injectivity or all-real regularity premises.

Import `RawIntervalCornerFinal`; prepend this scope's `objects/` to the existing
C3 whole_whitney_collar environment. The expanded raw consumer is
`Poincare4D.RawIntervalCorner.original_raw_two_corner_pieces` in `RawIntervalConsumer`.

The exact target was actually compiled before core work (`RawIntervalCornerTarget-001`,
exit 0, source SHA in `TARGET_FREEZE.json`). Final proof: `RawIntervalCornerFinal-004`, exit 0.
Expanded consumer: `RawIntervalConsumer-001`, exit 0.

## Actual construction

1. `curve_local_injective_velocity`: for a normed real curve with nonzero derivative
   at zero, project to the scalar product with that derivative. The scalar derivative
   is nonzero. The actual scalar inverse function theorem gives two-sided LOCAL
   injectivity; continuity of the derivative gives two-sided nonzero velocity.
   No assertion about the whole real extension is inferred from interval injectivity.
2. `exists_prescribed_local_corner_patch_local`: localizes the original DS102 proof
   to two prescribed neighborhoods of zero. Its SAME mixed-coordinate formula is
   retained globally; genuine source/target containments, a smaller positive radius,
   closed-square embedding, and all original sphere-locus / edge properties are proved.
   The output also retains the true larger-open-interval inclusion in both neighborhoods.
3. `prescribed_patch_mfderiv_injective_local` and
   `exists_actual_normal_quotient_basis_local` use coordinate velocities only on that
   actual open interval. `actualPrescribedCornerNormalFrame_local` retains the original
   inverse-chart quarter-turn lifts, their tangent-bundle continuity, and quotient bases.
4. `exists_actual_local_corner_normal_frame` obtains the actual transverse two-tube
   chart internally, derives the surviving coordinate velocity from endpoint ambient
   regularity, and applies the local producers. Neither a corner chart, patch, nor
   normal frame is a desired-result input.
5. The raw final uses only `A.arcs.left_regular/right_regular` at endpoints zero/one;
   `curve_reverse_regular_at` handles reversal by the actual manifold chain rule.
   Both output `CornerPiece` objects retain the same old definitions, not substitutes.

## Scope, provenance, limits

The local-patch proof is adapted from DeepSeek's original
`DS-102-prescribed-local-corner-patch/PrescribedLocalCornerPatch.lean`.
Derivative / normal-frame formulas are adapted from Codex's
`actual_prescribed_corner_immersion` and `actual_prescribed_corner_normal_frame`.
`SUPPLIER_PINS.json` binds those original files and the unchanged C3 targets.
Only this new scope is writable; no source in C3, Claude, DeepSeek, or integration was changed.
All failed attempts, successful compiler logs, source snapshots, and receipts are retained in `build/`.

This closes the **weak raw input → two actual local corner pieces** leaf.
It does not construct the full corner-matched ribbon, whole boundary collar, collar filling insertion,
global immersed Whitney disk, prescribed boundary framing, DET, or 2/3 cancellation.
The normal frame here is an actual local tangent-quotient frame, not a claim that the Whitney boundary framing extends.
Compiler warnings are only unused section assumptions and the inherited `haveI` style warning;
no mathematical obligation is hidden in a warning.
Independent milestone review remains the parent's responsibility.

## Kernel / safety gate

The all-owned std3 / safety gate is `AuditRawIntervalCorner.lean`.
Its final actual receipt and declaration counts are recorded in `VERIFICATION.json`.
It checks every imported declaration originating in the five owned mathematical modules,
including private / generated declarations, for only `propext`, `Classical.choice`, `Quot.sound`,
and rejects owned axioms, unsafe, partial, and implementedBy declarations.
It independently pins the original `TubeArcData`, `CornerPiece`, `PrescribedPatchData`,
and `ContinuousNormalFrameOn` declaration origins. No dependency rebuild is performed.
