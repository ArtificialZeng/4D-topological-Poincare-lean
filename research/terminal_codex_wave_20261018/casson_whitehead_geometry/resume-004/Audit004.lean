import ClaspAmbientOrientation
import ClaspZeroFraming
import Lean

/-! Native audit of every declaration in all six own compiled modules,
including this auditor and every private/compiler-generated declaration. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ClaspAmbientOrientation},
    {module := `ClaspZeroFraming}, {module := `Audit004}] {}
  let targets : Array Name := #[`ClaspSpanningDisk, `ClaspFourIntersections,
    `ClaspIntersectionSigns, `ClaspAmbientOrientation, `ClaspZeroFraming, `Audit004]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames do
    IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        let ax ← (collectAxioms n : CoreM (Array Name)).toIO'
          {fileName := "Audit004.lean", fileMap := FileMap.ofString ""} {env := env}
        unless ax.all (allowed.contains ·) do
          throw <| IO.userError s!"Unexpected axioms {n}: {ax}"
        IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
