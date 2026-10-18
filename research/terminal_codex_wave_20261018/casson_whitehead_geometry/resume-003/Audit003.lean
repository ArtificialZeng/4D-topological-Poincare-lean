import SignedClaspFraming
import Lean

/-! Native audit of every declaration in all six own compiled modules,
including the auditor and all compiler-generated/private declarations. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `SignedClaspFraming}, {module := `Audit003}] {}
  let targets : Array Name := #[`SignedClaspCurve, `SignedClaspTube,
    `SignedClaspDiagram, `SignedClaspConsumer, `SignedClaspFraming, `Audit003]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames do
    IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        let ax ← (collectAxioms n : CoreM (Array Name)).toIO'
          {fileName := "Audit003.lean", fileMap := FileMap.ofString ""} {env := env}
        unless ax.all (allowed.contains ·) do
          throw <| IO.userError s!"Unexpected axioms {n}: {ax}"
        IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
