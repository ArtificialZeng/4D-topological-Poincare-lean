import PCA2InjFinal
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,_) in env.constants.toList do
    if n.toString.endsWith ".noncore_ordered_inj" then logInfo m!"{n}"
