import HandleTypeIIIFlat
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let target := `Poincare4D.IdealHandleModel.typeIIIFlatTarget
  let proof := `Poincare4D.IdealHandleModel.typeIIIFlat_holds
  let some (.thmInfo info) := env.find? proof | throwError "Missing endpoint theorem {proof}"
  unless info.type == mkConst target do
    throwError "Endpoint is not exactly mkConst of frozen target: {info.type}"
  let some (.defnInfo ti) := env.find? target | throwError "Frozen target is not a definition"
  unless ti.type == mkSort Level.zero do throwError "Target is not Prop"
  let some idx := env.getModuleIdxFor? target | throwError "Missing frozen target origin"
  unless env.header.moduleNames[idx.toNat]! == `IdealHandleTargets do
    throwError "Wrong frozen-target module"
  let some pidx := env.getModuleIdxFor? proof | throwError "Missing proof origin"
  unless env.header.moduleNames[pidx.toNat]! == `HandleTypeIIIFlat do
    throwError "Wrong endpoint proof module"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FlatCellNeighborhood, `HandleTypeIIIFlat]
  let mut found : Array Name := #[]
  let mut names : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if owned.contains env.header.moduleNames[i]! then
      found := found.push env.header.moduleNames[i]!
      names := names ++ env.header.moduleData[i]!.constNames
  unless owned.all found.contains do throwError "Missing owned module: {found}"
  unless names.contains proof do throwError "Endpoint not in owned constants"
  -- Include any persistent declarations in this audit module itself, if any.
  for (n, _) in env.constants.toList do
    if (env.getModuleIdxFor? n).isNone then
      names := names.push n
  for n in names do
    let some ci := env.find? n | throwError "Missing constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy constant {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
  liftIO <| IO.println s!"OWNED_CONSTANTS {names.size}"
  liftIO <| IO.println "EXACT_FROZEN_TYPE_AND_MODULE_ORIGIN_PASS"
  liftIO <| IO.println "ALL_OWNED_SAFE_STD3_PASS"

#print axioms Poincare4D.IdealHandleModel.typeIIIFlat_holds
