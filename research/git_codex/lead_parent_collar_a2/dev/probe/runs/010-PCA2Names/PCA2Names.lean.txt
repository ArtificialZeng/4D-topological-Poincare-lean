import PCA2Profile
import Lean
open Lean Elab Command in
run_cmd do
  for (n, _) in (← getEnv).constants.toList do
    if (`Poincare4D.ExplicitPeriodicTube).isPrefixOf n && n.toString.contains "radius" then
      logInfo m!"{n}"
