# Actual integer prescribed section: usable proof APIs

Import `IntegerPrescribedMain` from this scope's `objects/` directory. Namespace: `Poincare4D.ActualIntegerPrescribedSection`. Official toolchain 4.35.0. No supplier rebuild.

## Exact producer

`integerPrescribedSectionTarget_holds` consumes the unchanged frozen target: original `B`, actual `B'`, old prescribed `theta`, `LiteralTheta theta`, original room and genuine `multiFittingLaws`, `multiInsertionLaws`, and literal equality `B'.beta = multiReplacement ... m`. It returns `Nonempty (IntegerPrescribedData B B' theta)`.

`integerReplacementSectionTarget_holds` additionally constructs `B'` internally from the raw insertion's actual smoothness, derivative injectivity and genuine target-interiority clauses. It does not require a caller-supplied successful disk.

For `P : IntegerPrescribedData B B' theta`, `integerInsertedSigma P e he` is the exact transported OLD section. The public literal theorem `integerInsertedSigma_value` in `IntegerPrescribedConsumer` proves its value is `Submodule.Quotient.mk (transportedPrescribedLift B B' theta (circleFrontier e he u))`, by reflexivity. No favorable framing was selected.

## Native geometry adapter

Import `IntegerPrescribedGeometry`:

- `integerPatchDisk room hf hil hbeta` derives the genuine all-integer `PatchDisk` native derivative data; it accepts no quotient success input.
- `multi_bottom_bounds room hf u` derives actual physical lower-edge bounds from the original fitting rectangle.
- `multi_actual_bottom_lift theta hlit room hf u` identifies the actual OLD prescribed vector with the original room-chart derivative of `theta.sign • e1`.

Import `IntegerPrescribedBottom`:

- `inside_frontier_bottom room hf p hp` identifies every physical frontier point in the actual changed strip with a genuine bottom point. It uses the actual source-interiority law, not an unproved boundary classification.
- `native_bottom_class_nonzero P u` proves the quotient of actual `nativePush P ... e1` is nonzero for every integer, from the original native derivative range and the proved model `bottom_e1_not_range`.
- `bottom_lift_push` proves the exact scalar factor `theta.sign / epsilon` between the old prescribed vector and the native pushed model vector.

## Honest scope

This closes actual total-quotient continuity and nonzero of the prescribed transported old vector on the entire source frontier for every integer-frequency insertion. It proves no desired winding value, no relative-coordinate matching, no extension across the disk, no whole-disk zero framing, no embedded disk, no DET and no full Poincare theorem. The new disk is represented by its actual smooth map; the old `ProtectedGenericDisk` / old normal-only `OpenWholeCollar` is not reused as a structure for it.
