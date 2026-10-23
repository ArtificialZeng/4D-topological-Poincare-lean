import HalfDiskInteriorFrontierRaw
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    for (mainName, rawName) in #[
      (`Poincare4D.ActualHalfDiskInteriorFrontier.halfDiskInteriorFrontierTarget_holds,
       `Poincare4D.ActualHalfDiskInteriorFrontier.actual_halfDisk_interior_frontier),
      (`Poincare4D.ActualHalfDiskInteriorFrontier.halfDiskClearingTransportTarget_holds,
       `Poincare4D.ActualHalfDiskInteriorFrontier.actual_halfDisk_clearing_transport)] do
      let main ← getConstInfo mainName
      let raw ← getConstInfo rawName
      unless ← Meta.isDefEq main.type raw.type do
        throwError "Literal raw target differs: {mainName}"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`HalfDiskInteriorFrontierTarget, `HalfDiskInteriorFrontierCore,
    `HalfDiskClearingTransportMain, `HalfDiskInteriorFrontierRaw]
  let owned := required ++ #[`AuditHalfDiskInteriorFrontier]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditHalfDiskInteriorFrontier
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
  liftIO <| IO.println "ACTUAL_HALFDISK_INTERIOR_FRONTIER_RAW_STD3_SAFETY_PASS"
  liftIO <| IO.println "EXACT_ORIGINAL_LENS_INTERIOR_FRONTIER; SAME_GLOBAL_HALFDISK_BETA_AND_G; NO_GLOBAL_CUTOFF_INJECTIVITY"
