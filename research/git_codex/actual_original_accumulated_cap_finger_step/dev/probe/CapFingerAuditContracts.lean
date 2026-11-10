import CapFingerMain
import CapFingerIteration
import Lean

set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let raw := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepTarget
  let lit := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepFullLiteralTarget
  let core := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepTarget_holds
  let iter := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerIterationTarget
  let iterProof := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerIterationTarget_holds
  let iffName := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStep_full_literal_iff
  let main := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.exact_raw_original_accumulated_cap_finger_step
  for (proof,target) in #[(core,raw),(iterProof,iter),(main,lit)] do
    let some (.thmInfo pi) := env.find? proof | throwError "Missing theorem {proof}"
    let some (.defnInfo ti) := env.find? target | throwError "Missing target {target}"
    unless pi.levelParams.length == ti.levelParams.length &&
        pi.type == mkConst target (pi.levelParams.map Level.param) do
      throwError "Changed frozen type {proof} {target}"
    liftIO <| IO.println s!"EXACT {proof} {target}"
  let some (.defnInfo ri) := env.find? raw | throwError "Missing raw"
  let some (.defnInfo li) := env.find? lit | throwError "Missing literal"
  let some (.thmInfo ci) := env.find? iffName | throwError "Missing literal equivalence"
  let levels := ri.levelParams.map Level.param
  let ct := ci.type.instantiateLevelParams ci.levelParams levels
  unless ct.isAppOfArity `Iff 2 && ct.getArg! 0 == mkConst raw levels && ct.getArg! 1 == mkConst lit levels do
    throwError "Changed literal equivalence"
  unless (← liftTermElabM <| Meta.isDefEq ri.value (li.value.instantiateLevelParams li.levelParams levels)) do
    throwError "Literal no longer expands raw"
  let some (.thmInfo mi) := env.find? main | throwError "Missing literal consumer"
  unless mi.value.getUsedConstants.contains core && mi.value.getUsedConstants.contains iffName do
    throwError "Literal consumer does not consume core and frozen equivalence"
  liftIO <| IO.println "FROZEN_RAW_LITERAL_ITERATION_EXACT LITERAL_CONSUMPTION_PASS"
