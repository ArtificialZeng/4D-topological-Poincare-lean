import NativeAddedFirstJet
import SignedDeterminantAlgebra
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IntegerSignedCrossingTarget, `NativeNormalJet, `NativeAddedFirstJet, `SignedDeterminantAlgebra, `AuditNativeSignedCP1]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeSignedCP1
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeSignedCP1
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditNativeSignedCP1 then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualIntegerSignedCrossing.native_added_first_jet,`Poincare4D.ActualIntegerSignedCrossing.room_normal_jet),
    (`Poincare4D.ActualIntegerSignedCrossing.native_added_first_jet,`Poincare4D.ActualIntegerGlobalInsertion.multi_plateau_derivative),
    (`Poincare4D.ActualIntegerSignedCrossing.native_added_first_jet,`Poincare4D.ActualIntegerPostInsertionLedger.integer_scaled_normal_derivative),
    (`Poincare4D.ActualIntegerSignedCrossing.native_added_first_jet,`Poincare4D.ActualIntegerFrequencyTwistPatch.multi_crossing_derivative),
    (`Poincare4D.ActualIntegerSignedCrossing.source_derivative_coordinates,`Poincare4D.ActualSourceOrientation.actualSourceOrientationTarget_holds)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual proof body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual supplier edge {n}, {c}"
  for (n,m) in #[
    (`Poincare4D.ActualSourceOrientation.actualSourceOrientationTarget_holds,`SourceOrientationCore),
    (`Poincare4D.ActualIntegerPostInsertionLedger.nativeIntegerSheetCrossingTarget_holds,`IntegerNativeCrossings),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.multi_crossing_derivative,`FrequencyIncidence)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier origin {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Wrong supplier origin {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_NATIVE_FULL_NORMAL_JET_AND_POSITIVE_SOURCE_ORIENTATION_ALL_OWNED_STD3_SAFETY_PASS"
