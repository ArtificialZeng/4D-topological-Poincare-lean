import ReverseClaspClassNormalization
import Lean
import Lean.Compiler.ImplementedByAttr

/-! Native inspection of all owned compiled declarations, including private
and generated names and the auditor's own declarations. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ReverseClaspClassNormalization}, {module := `Audit006}] {}
  let targets : Array Name := #[`ReverseClaspDisk, `ReverseClaspIntersections, `ReverseClaspAssembly, `ReverseClaspNormalCoordinates, `ReverseClaspLocalHomology, `ReverseClaspClassNormalization, `Audit006]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames do
    IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        let ownAxiom := match ci with
          | .axiomInfo _ => true
          | _ => false
        let implemented := (Compiler.getImplementedBy? env n).isSome
        if ownAxiom || ci.isUnsafe || ci.isPartial || implemented then
          throw <| IO.userError s!"Rejected declaration flags: {n}"
        let ax ← (collectAxioms n : CoreM (Array Name)).toIO'
          {fileName := "Audit006.lean", fileMap := FileMap.ofString ""} {env := env}
        unless ax.all (allowed.contains ·) do
          throw <| IO.userError s!"Unexpected axioms {n}: {ax}"
        IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ownAxiom}\t{ci.isUnsafe}\t{ci.isPartial}\t{implemented}\t{ax.toList}"
