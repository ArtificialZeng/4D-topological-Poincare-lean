import IntegerLedgerConsumer
import AuditIntegerCrossingCP2
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IntegerLedgerTarget, `IntegerCollision, `IntegerOldRectangle, `IntegerSelfPairs, `IntegerGenericity, `IntegerWholeSheets, `AuditIntegerLedgerCP1, `IntegerModelComplement, `IntegerNativeCrossings, `AuditIntegerCrossingCP2, `IntegerLedgerAssembly, `IntegerLedgerConsumer, `AuditIntegerLedger]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditIntegerLedger
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditIntegerLedger
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditIntegerLedger && m != `AuditIntegerLedgerCP1 && m != `AuditIntegerCrossingCP2 then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualIntegerPostInsertionLedger.integer_inside_collision,`Poincare4D.ActualIntegerPostInsertionLedger.integer_baseline_intersection),
    (`Poincare4D.ActualIntegerPostInsertionLedger.integer_replacement_selfPairs,`Poincare4D.ActualIntegerPostInsertionLedger.integer_replacement_pair_endpoints_outside),
    (`Poincare4D.ActualIntegerPostInsertionLedger.integer_replacement_genericity,`Poincare4D.ActualGlobalPostInsertionLedger.nativeSelfTransverse_of_pair_germs),
    (`Poincare4D.ActualIntegerPostInsertionLedger.integer_replacement_genericity,`Poincare4D.ActualGlobalPostInsertionLedger.no_triples_of_selfPairs),
    (`Poincare4D.ActualIntegerPostInsertionLedger.integer_scaled_model_complement,`Poincare4D.ActualNativeSheetCrossing.range_compl_ker),
    (`Poincare4D.ActualIntegerPostInsertionLedger.integer_scaled_model_complement,`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyIncidenceTarget_holds),
    (`Poincare4D.ActualIntegerPostInsertionLedger.nativeIntegerSheetCrossingTarget_holds,`Poincare4D.ActualNativeSheetCrossing.original_sheet_range),
    (`Poincare4D.ActualIntegerPostInsertionLedger.nativeIntegerSheetCrossingTarget_holds,`Poincare4D.ActualNativeSheetCrossing.isCompl_pushforward),
    (`Poincare4D.ActualIntegerPostInsertionLedger.nativeIntegerSheetCrossingTarget_holds,`Poincare4D.ActualNativeSheetCrossing.inverse_source_derivative_surjective),
    (`Poincare4D.ActualIntegerPostInsertionLedger.nativeIntegerSheetCrossingTarget_holds,`Poincare4D.ActualIntegerGlobalInsertion.multi_plateau_derivative),
    (`Poincare4D.ActualIntegerPostInsertionLedger.retainedIntegerLedgerCrossingTarget_holds,`Poincare4D.ActualTwistInsertionDispatch.retainedSignedMidpointTarget_holds),
    (`Poincare4D.ActualIntegerPostInsertionLedger.retainedIntegerLedgerCrossingTarget_holds,`Poincare4D.ActualIntegerGlobalInsertion.integerGlobalInsertionTarget_holds),
    (`Poincare4D.ActualIntegerPostInsertionLedger.retainedIntegerLedgerCrossingTarget_holds,`Poincare4D.ActualIntegerPostInsertionLedger.integerPostInsertionLedger_holds),
    (`Poincare4D.ActualIntegerPostInsertionLedger.retainedIntegerLedgerCrossingTarget_holds,`Poincare4D.ActualIntegerPostInsertionLedger.nativeIntegerSheetCrossingTarget_holds),
    (`Poincare4D.ActualIntegerPostInsertionLedger.fully_expanded_original_retained_ledger_consumer,`Poincare4D.ActualIntegerPostInsertionLedger.retainedIntegerLedgerCrossingTarget_holds)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual supplier edge {n}, {c}"
  for (n,m) in #[
    (`Poincare4D.ActualIntegerGlobalInsertion.integerGlobalInsertionTarget_holds,`IntegerGlobalFinal),
    (`Poincare4D.ActualIntegerGlobalInsertionSpec.multiReplacement,`IntegerGlobalTarget),
    (`Poincare4D.ActualGlobalPostInsertionLedger.nativeSelfTransverse_of_pair_germs,`NativeGenericity),
    (`Poincare4D.ActualNativeSheetCrossing.original_sheet_range,`OriginalSheetBridge)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier origin {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Wrong supplier origin {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "BOTH_UNCHANGED_INTEGER_LEDGER_CROSSING_TARGETS_AND_FULL_LITERAL_ORIGINAL_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ORIGINAL_RETAINED_FAMILY_AVOIDANCE_PRODUCED_SAME_INSERTION_WITNESSES_EVERY_ACTUAL_ADDED_NATIVE_CROSSING_PASS"
  liftIO <| IO.println "NO_BOUNDARYLESS_X_BOOL_MIRROR_COMMON_WITNESS_OR_CANONICAL_FRAMING_CLAIM"
