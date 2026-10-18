import OriginalHandleDeformation
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  liftIO do
    for owner in env.header.moduleNames do
      IO.println s!"LOAD\t{owner}\t{← findOLean owner}"
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index.toNat]!
      if owner == `OriginalHandleDeformation then
        if info.isAxiom then throwError "Own axiom {name}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {name}"
        if (Lean.Compiler.getImplementedBy? env name).isSome then throwError "implemented_by {name}"
        let axioms ← collectAxioms name
        unless axioms.all permitted.contains do throwError "Disallowed axioms for {name}: {axioms}"
        count := count + 1
        liftIO <| IO.println s!"OWNED\t{owner}\t{name}\t{isPrivateName name}\t{name.isInternalDetail}\t{axioms}"
  if count == 0 then throwError "Empty target census"
  liftIO <| IO.println s!"TOTAL\t{count}"
#check EdwardsKirbyRelativeHandle.exists_original_handle_deformation
#check EdwardsKirbyRelativeHandle.originalHandleDeformation
#check EdwardsKirbyRelativeHandle.originalHandleDeformation_zero
#check EdwardsKirbyRelativeHandle.originalHandleDeformation_sourceBoundary
#check EdwardsKirbyRelativeHandle.originalHandleDeformation_one_central
#check EdwardsKirbyRelativeHandle.originalHandleDeformation_inclusion
