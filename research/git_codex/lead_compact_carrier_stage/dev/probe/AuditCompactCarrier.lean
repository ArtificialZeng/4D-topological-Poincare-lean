import CompactCarrierProof
import Lean

set_option autoImplicit false

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`CompactCarrierTarget, `CompactCarrierProof]
  let allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut ownedNames : Array Name := #[]
  for moduleName in ownedModules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == moduleName then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty owned module {moduleName}"
        ownedNames := ownedNames ++ names
    unless found do throwError "Missing owned module {moduleName}"
  let target := `Poincare4D.CompactCarrierStage.compactCarrierStageTarget
  let proof := `Poincare4D.CompactCarrierStage.compactCarrierStageTarget_holds
  for n in #[target, proof] do
    unless ownedNames.contains n do throwError "Owned enumeration misses {n}"
  let some proofInfo := env.find? proof | throwError "Missing proof {proof}"
  unless proofInfo.type == mkConst target do
    throwError "Proof has a different type from the frozen target"
  for n in ownedNames do
    let some ci := env.find? n | throwError "Unknown owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Owned unsafe/partial/implementedBy constant {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowedAxioms.contains do
      throwError "Nonstandard axioms for {n}: {axioms}"
    liftIO <| IO.println s!"OWNED {n} AXIOMS {axioms}"
  -- Walk every owned declaration's type and body, including opaque proofs.
  -- Missing constants are errors, including any encountered in imported bodies.
  let mut todo := ownedNames
  let mut seen : Std.HashSet Name := {}
  let mut reachedAxioms : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some ci := env.find? n | throwError "Unknown constant in closure {n}"
    seen := seen.insert n
    if ci.isAxiom then
      unless allowedAxioms.contains n do throwError "Nonstandard closure axiom {n}"
      reachedAxioms := reachedAxioms.insert n
    todo := todo ++ ci.type.getUsedConstants
    if let some value := ci.value? (allowOpaque := true) then
      todo := todo ++ value.getUsedConstants
  for (n, expectedModule) in #[
      (`Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization,
        `OriginalCountableMorseDecomposition),
      (`Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization.point,
        `OriginalCountableMorseDecomposition),
      (`Poincare4D.CountableBufferedAttachments.stages, `ActualCountableTower),
      (`Poincare4D.CountableBufferedAttachments.colimitInclusion, `ActualCountableColimit)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == expectedModule do
      throwError "Wrong supplier module for {n}: {env.header.moduleNames[idx.toNat]!}"
    unless seen.contains n do throwError "Supplier absent from actual closure {n}"
  liftIO <| IO.println s!"OWNED_COUNT {ownedNames.size} CLOSURE_COUNT {seen.size} AXIOM_COUNT {reachedAxioms.size}"
  liftIO <| IO.println "COMPACT_CARRIER_EXACT_TYPE_OWNED_SAFETY_STD3_CLOSURE_PASS"

#print Poincare4D.CompactCarrierStage.compactCarrierStageTarget
#print axioms Poincare4D.CompactCarrierStage.compactCarrierStageTarget_holds
