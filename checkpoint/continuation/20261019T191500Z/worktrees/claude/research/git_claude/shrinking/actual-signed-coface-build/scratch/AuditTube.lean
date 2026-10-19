import ActualCutGeneratorBallTube
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let pre := `Poincare4D.ActualCutGeneratorBallTube
  let names := env.constants.fold (init := #[]) fun acc n _ => if pre.isPrefixOf n then acc.push n else acc
  let mut bad : Nat := 0
  for n in names.qsort (fun a b => a.toString < b.toString) do
    let axs ← Lean.collectAxioms n
    let ok := axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
    if !ok then bad := bad + 1
    logInfo m!"{n}: {axs.toList}"
  logInfo m!"AUDIT declarations={names.size} nonstandard={bad}"
