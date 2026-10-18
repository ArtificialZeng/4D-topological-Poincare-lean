import ContractCheck
import Lean

/-! Native audit of every compiled declaration in both own modules,
including this auditor's private and generated declarations. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ContractCheck}, {module := `Audit}] {}
  let targets : Array Name := #[`ContractCheck, `Audit]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames do
    IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        let ax ← (collectAxioms n : CoreM (Array Name)).toIO'
          {fileName := "Audit.lean", fileMap := FileMap.ofString ""} {env := env}
        unless ax.all (allowed.contains ·) do
          throw <| IO.userError s!"Unexpected axioms {n}: {ax}"
        IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
