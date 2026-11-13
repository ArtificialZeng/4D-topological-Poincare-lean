import TriadContractR51Target
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut out := #[]
  for (n,_) in env.constants.toList do
    let s := n.toString
    if (s.splitOn "integralRelativeHomologyMap").length > 1 && (s.splitOn "._").length == 1 && (s.splitOn "match_").length == 1 then out := out.push s
  logInfo m!"{out}"
