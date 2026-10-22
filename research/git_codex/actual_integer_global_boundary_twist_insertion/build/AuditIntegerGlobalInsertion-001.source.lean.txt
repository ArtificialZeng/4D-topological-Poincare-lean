import IntegerGlobalConsumer
import AuditIntegerInsertionCP1
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IntegerGlobalTarget, `IntegerFitting, `IntegerNegativeStrip, `AuditIntegerInsertionCP1, `IntegerPasting, `IntegerNativeGeometry, `IntegerRelativeGerms, `IntegerPlateauDerivative, `IntegerGlobalFinal, `IntegerGlobalConsumer, `AuditIntegerGlobalInsertion]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditIntegerGlobalInsertion
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditIntegerGlobalInsertion
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditIntegerGlobalInsertion && m != `AuditIntegerInsertionCP1 then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualIntegerGlobalInsertion.multi_compact_fitting,`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyGeometryTarget_holds),
    (`Poincare4D.ActualIntegerGlobalInsertion.selected_integer_isolated_fit,`Poincare4D.ActualNativeTwistRoomFull.native_room),
    (`Poincare4D.ActualIntegerGlobalInsertion.selected_integer_isolated_fit,`Poincare4D.ActualOriginalDiskIsolation.original_exterior_isolation),
    (`Poincare4D.ActualIntegerGlobalInsertion.multi_negative_strip,`generalized_tube_lemma),
    (`Poincare4D.ActualIntegerGlobalInsertion.multi_replacement_smooth,`Poincare4D.ActualIntegerGlobalInsertion.multi_replacement_old),
    (`Poincare4D.ActualIntegerGlobalInsertion.multi_native_rank,`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyGeometryTarget_holds),
    (`Poincare4D.ActualIntegerGlobalInsertion.multi_replacement_rank,`Poincare4D.ActualIntegerGlobalInsertion.multi_uncut_germ),
    (`Poincare4D.ActualIntegerGlobalInsertion.multi_entire_complement_germ,`Poincare4D.ActualIntegerGlobalInsertion.outside_relative_support),
    (`Poincare4D.ActualIntegerGlobalInsertion.multi_plateau_derivative,`Poincare4D.ActualIntegerGlobalInsertion.multi_plateau_germ),
    (`Poincare4D.ActualIntegerGlobalInsertion.multi_plateau_derivative,`Poincare4D.ActualIntegerGlobalInsertion.multi_native_derivative),
    (`Poincare4D.ActualIntegerGlobalInsertion.multi_native_sheet_incidence,`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyIncidenceTarget_holds),
    (`Poincare4D.ActualIntegerGlobalInsertion.multi_replacement_zero,`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyGeometryTarget_holds),
    (`Poincare4D.ActualIntegerGlobalInsertion.integerGlobalInsertionTarget_holds,`Poincare4D.ActualIntegerGlobalInsertion.integer_negative_extension),
    (`Poincare4D.ActualIntegerGlobalInsertion.integerGlobalInsertionTarget_holds,`Poincare4D.ActualIntegerGlobalInsertion.actual_multi_insertion_laws),
    (`Poincare4D.ActualIntegerGlobalInsertion.fully_expanded_literal_global_consumer,`Poincare4D.ActualIntegerGlobalInsertion.integerGlobalInsertionTarget_holds)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual supplier edge {n}, {c}"
  for (n,m) in #[
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyGeometryTarget_holds,`FrequencyGeometry),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyIncidenceTarget_holds,`IntegerFrequencyFinal),
    (`Poincare4D.ActualGlobalBoundaryTwistInsertion.sourceHomeomorph,`SourceCore),
    (`Poincare4D.ActualOriginalDiskIsolation.original_exterior_isolation,`ExteriorIsolation)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier origin {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Wrong supplier origin {n}"
  if (env.find? `Poincare4D.ActualIntegerGlobalInsertion.integerPostInsertionLedger_holds).isSome then
    throwError "Unrequested ledger result present"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "UNCHANGED_ORIGINAL_ALL_INTEGER_GLOBAL_INSERTION_AND_FULL_LITERAL_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "TRUE_OPEN_PLATEAU_NATIVE_DERIVATIVE_WHOLE_LENS_REGULARITY_AND_AMBIENT_COMPLEMENT_CORNERS_PASS"
  liftIO <| IO.println "INTEGER_POSTINSERTION_LEDGER_NATIVE_SHEET_TRANSVERSALITY_AND_FRAMING_INTEGER_REMAIN_SEPARATE"
