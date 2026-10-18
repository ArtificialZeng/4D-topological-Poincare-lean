import ActualJointSlabHandles
import Lean

open Lean Elab Command in
run_cmd do
  let environment ← getEnv
  let wanted : Array Name := #[`JointHandleSeparation, `ActualJointSlabHandles]
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut found := 0
  for (declaration, info) in environment.constants.toList do
    if let some ownerIndex := environment.getModuleIdxFor? declaration then
      let owner := environment.header.moduleNames[ownerIndex.toNat]!
      if wanted.contains owner then
        let dependencies ← collectAxioms declaration
        unless dependencies.all permitted.contains do
          throwError "Forbidden axiom dependencies for {declaration}: {dependencies}"
        if info.isAxiom then
          throwError "Own axiomatic declaration: {declaration}"
        if info.isUnsafe then
          throwError "Own unsafe declaration: {declaration}"
        found := found + 1
        liftIO <| IO.println s!"OWNED\t{owner}\t{declaration}\t{isPrivateName declaration}\t{declaration.isInternalDetail}\t{dependencies}"
  if found == 0 then
    throwError "No target declarations were inspected"
  liftIO <| IO.println s!"TOTAL\t{found}"
