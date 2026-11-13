import H3TargetR2
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    let s := n.toString
    if (s.splitOn "ThreadingContract").length > 1 && ((s.splitOn "nstance").length > 1 || (s.splitOn "inst").length > 1 || (s.splitOn "charted").length > 1|| (s.splitOn "Charted").length > 1) then logInfo s
