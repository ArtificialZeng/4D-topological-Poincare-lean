import OriginalRoundPreparationRaw
import Lean

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualRoundMixedTransport.originalRoundClearingPreparationTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualRoundMixedTransport.actual_original_round_clearing_preparation
    unless main.type == mkConst `Poincare4D.ActualRoundMixedTransport.originalRoundClearingPreparationTarget do
      throwError "Original main type changed or gained premises"
    unless ← Meta.isDefEq main.type raw.type do throwError "Expanded original raw differs"
    let core ← getConstInfo `Poincare4D.ActualRoundMixedTransport.roundMixedTransportTarget_holds
    unless core.type == mkConst `Poincare4D.ActualRoundMixedTransport.roundMixedTransportTarget do
      throwError "Transport core type changed or gained premises"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`RoundTransportTarget, `RoundTransportGeometry,
    `RoundTransportDifferential, `RoundTransportCore, `OriginalRoundPreparationTarget,
    `OriginalRoundPreparationMain, `OriginalRoundPreparationRaw]
  let owned := required ++ #[`AuditRoundTransport]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditRoundTransport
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
  liftIO <| IO.println "ORIGINAL_RAW_TWO_SOURCE_INPUTS_DISCHARGED_STD3_SAFETY_PASS"
  liftIO <| IO.println "FINITE_EXCEPTION_PREPARATION_NOT_CLEARING_EMBEDDING_OR_DET"
