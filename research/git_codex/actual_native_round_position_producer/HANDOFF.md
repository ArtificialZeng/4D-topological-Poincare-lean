# Native round Position consumer handoff

Status: main and literal raw consumer actually compiled; exact type and ALL 11 std3/safety gates PASS, 84 recorded-evidence checks PASS, current modules zero warnings. Proof commit: `2bc87266721f6c3ddb92ace50bb4defb24e9800b` (exact 36-file manifest).

Import `NativeRoundPositionMain` or `NativeRoundPositionRaw`. Namespace: `Poincare4D.ActualNativeRoundPositionProducer`.

- `nativeRoundPreparedPositionTarget_holds` proves the exact frozen target.
- `actual_native_round_prepared_position` spells out the entire original telescope and every resulting field literally, and is checked definitionally against the target and main theorem.
- `originalSphereMap_normal` derives the normal-condition field with empty exceptional set from the whole original normalSlice closed embedding; no successful normal-position assumption is used.

The result retains the same original O/T/Q/S/a/b/A/gammaL/gammaR/E/W/F/N, the same V and Bnew prepared by the existing original-round StartData producer, and the same alpha. It adds the existing `Position (I:=sphereComplexModel) (J:=JFour)` for `originalSphereMap O T a`, `roundDiskMap Bnew.beta alpha`, its `roundExceptionSet`, and fixed exit `-Complex.I`, plus sphere membership and exception avoidance.

All interior StartData and the actual ExitData are outputs. The former comes from originalRoundStartDataTarget_holds; the latter from actual_original_round_exit_data with U = univ. The fixed-exit regularity supplier uses that same Bnew and alpha. There is no added SC X or JFour.Boundaryless premise.

The next consumer still needs a legitimate route to the actual clearing theorem. Position on the original possibly bordered JFour target does not itself supply a boundaryless work region or clearing isotopy. No embedded Whitney disk, DET, infinite Casson, handle cancellation or original full theorem is claimed.

Use the saved environment and `python3 environment/build.py MODULE` only for a needed owned module. `python3 verify_recorded_evidence.py` rechecks current recorded source/object/log receipts without rebuilding upstream suppliers. NativeRoundPositionTarget and Core remain exactly the original root-compiled bytes.
