import H3AssemblyR3
import Lean
open Lean Elab Command in
run_cmd do
  for (n, _) in (← getEnv).constants.toList do
    if (n.toString.endsWith "integralRelativeHomology") ||
        (n.toString.endsWith "integralRelativeHomologyMap") ||
        (n.toString.endsWith "singularChainComplex") ||
        (n.toString.endsWith "relativeChainComplex") then
      logInfo m!"{n}"
