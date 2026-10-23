import CorrectedFiniteStagesRaw
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.correctedFiniteRelationTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.raw_correctedFiniteRelationTarget
    let target ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.correctedFiniteRelationTarget
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Raw type mismatch: correctedFiniteRelationTarget"
    unless ← Meta.isDefEq main.type (mkConst target.name) do
      throwError "Frozen target mismatch: correctedFiniteRelationTarget"
    let main ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.correctedFiniteEmbeddingTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.raw_correctedFiniteEmbeddingTarget
    let target ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.correctedFiniteEmbeddingTarget
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Raw type mismatch: correctedFiniteEmbeddingTarget"
    unless ← Meta.isDefEq main.type (mkConst target.name) do
      throwError "Frozen target mismatch: correctedFiniteEmbeddingTarget"
    let main ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.correctedFiniteFinalTopologyTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.raw_correctedFiniteFinalTopologyTarget
    let target ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.correctedFiniteFinalTopologyTarget
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Raw type mismatch: correctedFiniteFinalTopologyTarget"
    unless ← Meta.isDefEq main.type (mkConst target.name) do
      throwError "Frozen target mismatch: correctedFiniteFinalTopologyTarget"
    let main ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.correctedColimitTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.raw_correctedColimitTarget
    let target ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.correctedColimitTarget
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Raw type mismatch: correctedColimitTarget"
    unless ← Meta.isDefEq main.type (mkConst target.name) do
      throwError "Frozen target mismatch: correctedColimitTarget"
    let main ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.finiteWindowHomeomorph
    let raw ← getConstInfo `Poincare4D.ActualCorrectedInfiniteCasson.raw_finiteWindowHomeomorph
    unless ← Meta.isDefEq main.type raw.type do throwError "Window comparison raw type mismatch"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`CorrectedFiniteStagesTarget, `CorrectedFiniteStagesCore, `CorrectedStageSystem, `CorrectedColimit, `CorrectedWindowComparison, `CorrectedFiniteConsumers, `CorrectedFiniteStagesRaw]
  let owned := required ++ #[`AuditCorrectedInfiniteCasson]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditCorrectedInfiniteCasson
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
  liftIO <| IO.println "CORRECTED_INFINITE_CASSON_FULL_RAW_STD3_SAFETY_PASS"
