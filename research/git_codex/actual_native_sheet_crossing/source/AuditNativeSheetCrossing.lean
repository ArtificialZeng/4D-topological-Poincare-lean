import ExpandedNativeCrossingConsumer
import AuditCrossingCP1
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SheetCrossingTarget, `CombinedCrossingTarget, `ModelComplement, `OriginalSheetBridge, `NativeCrossing, `CrossingAssembly, `ExpandedNativeCrossingConsumer, `AuditCrossingCP1, `AuditNativeSheetCrossing]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeSheetCrossing
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeSheetCrossing
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && !(#[`AuditNativeSheetCrossing,`AuditCrossingCP1].contains m) then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualNativeSheetCrossing.scaled_model_complement,`Poincare4D.ActualSheetCrossingTransversalitySpec.existingModelCrossingTarget_holds),
    (`Poincare4D.ActualNativeSheetCrossing.scaled_model_complement,`Poincare4D.ActualNativeSheetCrossing.range_compl_ker),
    (`Poincare4D.ActualNativeSheetCrossing.original_sheet_range,`Poincare4D.ActualNativeTwistRoom.NativeRoom.sheet_values),
    (`Poincare4D.ActualNativeSheetCrossing.original_sheet_range,`Filter.EventuallyEq.mfderiv_eq),
    (`Poincare4D.ActualNativeSheetCrossing.nativeSheetCrossingTarget_holds,`Poincare4D.ActualNativeSheetCrossing.original_sheet_range),
    (`Poincare4D.ActualNativeSheetCrossing.nativeSheetCrossingTarget_holds,`Poincare4D.ActualNativeSheetCrossing.scaled_model_complement),
    (`Poincare4D.ActualNativeSheetCrossing.nativeSheetCrossingTarget_holds,`Poincare4D.ActualGlobalBoundaryTwistInsertion.room_mdifferentiable),
    (`Poincare4D.ActualNativeSheetCrossing.nativeSheetCrossingTarget_holds,`Poincare4D.ActualGlobalBoundaryTwistInsertion.replacement_derivative),
    (`Poincare4D.ActualNativeSheetCrossing.nativeSheetCrossingTarget_holds,`Poincare4D.ActualNativeSheetCrossing.inverse_source_derivative_surjective),
    (`Poincare4D.ActualNativeSheetCrossing.originalNativeSheetCrossingTarget_holds,`Poincare4D.ActualSheetCrossingTransversalitySpec.same_fitting_native_crossing_consumer),
    (`Poincare4D.ActualNativeSheetCrossing.combinedLedgerNativeCrossingTarget_holds,`Poincare4D.ActualGlobalPostInsertionLedger.retainedSignedPostInsertionTarget_holds),
    (`Poincare4D.ActualNativeSheetCrossing.combinedLedgerNativeCrossingTarget_holds,`Poincare4D.ActualNativeSheetCrossing.nativeSheetCrossingTarget_holds),
    (`Poincare4D.ActualNativeSheetCrossing.exact_native_sheet_crossing_raw_consumer,`Poincare4D.ActualNativeSheetCrossing.nativeSheetCrossingTarget_holds),
    (`Poincare4D.ActualNativeSheetCrossing.exact_original_native_sheet_crossing_expanded_consumer,`Poincare4D.ActualNativeSheetCrossing.originalNativeSheetCrossingTarget_holds),
    (`Poincare4D.ActualNativeSheetCrossing.exact_same_ledger_native_crossing_expanded_consumer,`Poincare4D.ActualNativeSheetCrossing.combinedLedgerNativeCrossingTarget_holds)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual edge {n}, {c}"
  for (n,m) in #[
    (`Poincare4D.ActualSheetCrossingTransversalitySpec.existingModelCrossingTarget_holds,`SheetCrossingConsumer),
    (`Poincare4D.ActualGlobalBoundaryTwistInsertion.replacement_derivative,`DerivativeCore),
    (`Poincare4D.ActualGlobalBoundaryTwistInsertion.room_mdifferentiable,`ChartCore),
    (`Poincare4D.ActualGlobalPostInsertionLedger.retainedSignedPostInsertionTarget_holds,`PostInsertionAssembly),
    (`Poincare4D.ActualNativeTwistRoom.NativeRoom,`NativeTwistRoomTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing sealed supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Sealed API shadowed {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "BOTH_UNCHANGED_NATIVE_SHEET_CROSSING_TARGETS_AND_SAME_LEDGER_EXPANDED_CONSUMERS_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ACTUAL_GLOBAL_REPLACEMENT_ORIGINAL_NORMALSLICE_NATIVE_COMPLEMENT_BOTH_SIGNS_PASS"
  liftIO <| IO.println "NO_BOUNDARYLESS_X_OR_AMBIENT_ORIENTATION_INTEGER_CLAIM"
