import OriginalCubeDeformation
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut found := 0
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for owner in env.header.moduleNames do
      IO.println s!"LOAD\t{owner}\t{← findOLean owner}"
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index.toNat]!
      if owner == `OriginalCubeDeformation then
        let axioms ← collectAxioms name
        unless axioms.all permitted.contains do
          throwError "Nonstandard axioms for {name}: {axioms}"
        if info.isAxiom then throwError "Own axiom {name}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial declaration {name}"
        if (Lean.Compiler.getImplementedBy? env name).isSome then throwError "implemented_by {name}"
        found := found + 1
        liftIO <| IO.println s!"OWNED\t{owner}\t{name}\t{isPrivateName name}\t{name.isInternalDetail}\t{axioms}"
  if found == 0 then throwError "Empty target audit"
  liftIO <| IO.println s!"TOTAL\t{found}"
#check EdwardsKirbyPeriodization.exists_original_cube_deformation
