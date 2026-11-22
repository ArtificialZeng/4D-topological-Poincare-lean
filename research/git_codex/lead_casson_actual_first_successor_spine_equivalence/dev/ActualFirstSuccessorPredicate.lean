import ActualFirstSuccessorComposite
open Lean Elab Command
run_cmd do
  let env ← getEnv
  logInfo m!"ContinuousMap.IsHomotopyEquiv available: {env.contains `ContinuousMap.IsHomotopyEquiv}"
