import SingleFlatCellCompletion
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CompletionEndControl, `CompletionProper,
    `CompletionCompactChart, `CompletionLocalShrinking, `SingleFlatCellCompletion]
  let mut names : Array Name := #[]
  let mut found : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if owned.contains env.header.moduleNames[i]! then
      found := found.push env.header.moduleNames[i]!
      names := names ++ env.header.moduleData[i]!.constNames
  unless owned.all found.contains do throwError "Missing owned modules: {found}"
  for n in names do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if ci.isAxiom then throwError "New axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
  let target := `Poincare4D.IdealHandleModel.singleFlatCellCompletionTarget
  let proof := `Poincare4D.IdealHandleModel.singleFlatCellCompletion_holds
  let some (.defnInfo tc) := env.find? target | throwError "Frozen target is not a definition"
  unless tc.type == mkSort Level.zero do throwError "Frozen target is not Prop"
  let some idx := env.getModuleIdxFor? target | throwError "No frozen target provenance"
  unless env.header.moduleNames[idx.toNat]! == `IdealHandleTargets do
    throwError "Frozen target does not originate in IdealHandleTargets"
  let some (.thmInfo pc) := env.find? proof | throwError "Missing endpoint theorem"
  unless pc.type == mkConst target do throwError "Endpoint type is not EXACTLY mkConst of frozen target"
  unless names.contains proof do throwError "Endpoint is not owned"
  let used := pc.value.getUsedConstants
  for required in #[`Poincare4D.IdealHandleModel.exists_controlled_completion,
      `Poincare4D.IdealHandleModel.majorant_of_single_flatFourCell] do
    unless used.contains required do throwError "Missing actual supplier consumption {required}"
  liftIO <| IO.println s!"OWNED_MODULES {found}"
  liftIO <| IO.println s!"OWNED_CONSTANTS {names.size}"
  for n in names do liftIO <| IO.println s!"SAFE_STD3 {n}"
  liftIO <| IO.println "EXACT_FROZEN_TYPE_AND_PROVENANCE_PASS"
  liftIO <| IO.println "SINGLE_FLAT_CELL_COMPLETION_SAFE_STD3_PASS"

#print axioms Poincare4D.IdealHandleModel.singleFlatCellCompletion_holds
