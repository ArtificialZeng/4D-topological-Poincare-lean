import H345MasterR4
/-! Probe (no receipt): every module transitively imported by the master frame. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames.toList.filter fun m =>
    let r := m.getRoot
    !(r == `Mathlib || r == `Init || r == `Std || r == `Lean || r == `Batteries || r == `Aesop ||
      r == `Qq || r == `Plausible || r == `ProofWidgets || r == `LeanSearchClient || r == `ImportGraph)
  IO.FS.writeFile "../master_imports.txt" (String.intercalate "\n" (mods.map toString) ++ "\n")
  logInfo m!"project modules imported: {mods.length}"
