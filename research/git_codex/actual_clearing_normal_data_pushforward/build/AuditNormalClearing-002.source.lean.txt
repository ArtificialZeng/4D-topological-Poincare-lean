import NormalClearingRaw
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    for (targetName, mainName, rawName) in #[
      (`Poincare4D.ActualClearingNormalDataPushforward.doubleDataPushforwardTarget,
       `Poincare4D.ActualClearingNormalDataPushforward.doubleDataPushforwardTarget_holds,
       `Poincare4D.ActualClearingNormalDataPushforward.actual_double_data_pushforward),
      (`Poincare4D.ActualClearingNormalDataPushforward.regularDataPushforwardTarget,
       `Poincare4D.ActualClearingNormalDataPushforward.regularDataPushforwardTarget_holds,
       `Poincare4D.ActualClearingNormalDataPushforward.actual_regular_data_pushforward),
      (`Poincare4D.ActualClearingNormalDataPushforward.nativePreparedNormalClearingTarget,
       `Poincare4D.ActualClearingNormalDataPushforward.nativePreparedNormalClearingTarget_holds,
       `Poincare4D.ActualClearingNormalDataPushforward.actual_native_prepared_normal_clearing),
      (`Poincare4D.ActualClearingNormalDataPushforward.originalSingleDiskNormalClearingTarget,
       `Poincare4D.ActualClearingNormalDataPushforward.originalSingleDiskNormalClearingTarget_holds,
       `Poincare4D.ActualClearingNormalDataPushforward.actual_original_single_disk_normal_clearing) ] do
      let main ← Meta.mkConstWithFreshMVarLevels mainName
      let raw ← Meta.mkConstWithFreshMVarLevels rawName
      let mainType ← Meta.inferType main
      let rawType ← Meta.inferType raw
      unless ← Meta.isDefEq mainType (← Meta.mkConstWithFreshMVarLevels targetName) do
        throwError "Main has extra hypotheses: {mainName}"
      unless ← Meta.isDefEq mainType rawType do
        throwError "Literal raw target differs: {rawName}"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`NormalClearingTarget, `NormalDataPushforwardCore,
    `NativeNormalClearingCore, `OriginalNormalClearingMain, `NormalClearingRaw]
  let owned := required ++ #[`AuditNormalClearing]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNormalClearing
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert m (counts.getD m 0 + 1)
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for name in required do
    if counts.getD name 0 == 0 then throwError "Empty owned module: {name}"
    liftIO <| IO.println s!"MODULE\t{name}\t{counts.getD name 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println "ACTUAL_CLEARING_NORMAL_DATA_PUSHFORWARD_EXACT_RAW_STD3_SAFETY_PASS"
  liftIO <| IO.println "SAME_CLEARED_MAP_FINITE_DOUBLE_DATA_NOT_EMBEDDING_OR_GEOMETRIC_DUAL"
