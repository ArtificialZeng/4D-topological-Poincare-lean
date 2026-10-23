import ClearedStationaryOpenRaw
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    for (targetName, mainName, rawName) in #[
      (`Poincare4D.ActualClearedStationaryOpenGerm.clearedStationaryOpenGermTarget,
       `Poincare4D.ActualClearedStationaryOpenGerm.clearedStationaryOpenGermTarget_holds,
       `Poincare4D.ActualClearedStationaryOpenGerm.actual_same_cleared_open_germ),
      (`Poincare4D.ActualClearedStationaryOpenGerm.originalClearedHalfDiskPrimitivesTarget,
       `Poincare4D.ActualClearedStationaryOpenGerm.originalClearedHalfDiskPrimitivesTarget_holds,
       `Poincare4D.ActualClearedStationaryOpenGerm.actual_original_cleared_halfdisk_primitives),
      (`Poincare4D.ActualClearedStationaryOpenGerm.originalClearedOpenHalfDiskPrimitivesTarget,
       `Poincare4D.ActualClearedStationaryOpenGerm.originalClearedOpenHalfDiskPrimitivesTarget_holds,
       `Poincare4D.ActualClearedStationaryOpenGerm.actual_original_cleared_open_halfdisk_primitives)] do
      let main ← getConstInfo mainName
      let raw ← getConstInfo rawName
      unless ← Meta.isDefEq main.type (← Meta.mkConstWithFreshMVarLevels targetName) do
        throwError "Main has extra hypotheses: {mainName}"
      unless ← Meta.isDefEq main.type raw.type do
        throwError "Literal raw target differs: {rawName}"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`ClearedStationaryOpenTarget, `ClearedStationaryOpenCore, `OriginalClearedHalfDiskTarget, `OriginalClearedHalfDiskMain, `OriginalClearedOpenHalfDiskTarget, `OriginalClearedOpenHalfDiskMain, `ClearedStationaryOpenRaw]
  let owned := required ++ #[`AuditClearedStationaryOpen]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditClearedStationaryOpen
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
  liftIO <| IO.println "ACTUAL_SAME_CLEARED_OPEN_HALF_DISK_EXACT_RAW_STD3_SAFETY_PASS"
  liftIO <| IO.println "SAME_ORIGINAL_DISK_CLEARED_MAP_SOURCE_CHART_AND_OPEN_GERM"
