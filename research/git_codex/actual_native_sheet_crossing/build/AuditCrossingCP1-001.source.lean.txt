import OriginalSheetBridge
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SheetCrossingTarget, `CombinedCrossingTarget, `ModelComplement, `OriginalSheetBridge, `AuditCrossingCP1]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditCrossingCP1
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditCrossingCP1
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditCrossingCP1 then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualNativeSheetCrossing.scaled_model_complement,`Poincare4D.ActualSheetCrossingTransversalitySpec.existingModelCrossingTarget_holds),
    (`Poincare4D.ActualNativeSheetCrossing.scaled_model_complement,`Poincare4D.ActualNativeSheetCrossing.range_compl_ker),
    (`Poincare4D.ActualNativeSheetCrossing.original_sheet_range,`Poincare4D.ActualNativeTwistRoom.NativeRoom.sheet_values),
    (`Poincare4D.ActualNativeSheetCrossing.original_sheet_range,`Filter.EventuallyEq.mfderiv_eq)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual edge {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "SCALED_MODEL_COMPLEMENT_AND_ORIGINAL_WHOLE_SPHERE_NATIVE_RANGE_BRIDGE_STD3_SAFETY_PASS"
  liftIO <| IO.println "ACTUAL_OPEN_SHEET_GERM_AND_SPHERE_CHART_INVERSE_PASS"
  liftIO <| IO.println "NO_BOUNDARYLESS_X_OR_AMBIENT_ORIENTATION_INTEGER_CLAIM"
