import CompactCrossDiskRaw
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualCompactCrossDiskPreparation.compactCrossDiskPreparationTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualCompactCrossDiskPreparation.raw_compactCrossDiskPreparationTarget
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Frozen full raw type differs: compactCrossDiskPreparationTarget"
    let main ← getConstInfo `Poincare4D.ActualCompactCrossDiskPreparation.fixedSheetRetainingTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualCompactCrossDiskPreparation.raw_fixedSheetRetainingTarget
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Frozen full raw type differs: fixedSheetRetainingTarget"
    let main ← getConstInfo `Poincare4D.ActualCompactCrossDiskPreparation.finiteFixedSheetsPreparationTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualCompactCrossDiskPreparation.raw_finiteFixedSheetsPreparationTarget
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Frozen full raw type differs: finiteFixedSheetsPreparationTarget"
    let main ← getConstInfo `Poincare4D.ActualCompactCrossDiskPreparation.compactCrossDiskFamilyPreparationTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualCompactCrossDiskPreparation.raw_compactCrossDiskFamilyPreparationTarget
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Frozen full raw type differs: compactCrossDiskFamilyPreparationTarget"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`CompactCrossDiskTarget, `CompactCrossDiskBridge, `FiniteProtectedSheetsTarget, `FixedSheetRetainingCore, `FiniteProtectedSheetsCore, `CompactCrossDiskCore, `CompactCrossDiskRaw]
  let owned := required ++ #[`AuditCompactCrossDisk]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditCompactCrossDisk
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
  liftIO <| IO.println "FINITE_ACTUAL_COMPACT_CROSS_DISK_FULL_RAW_STD3_SAFETY_PASS"
