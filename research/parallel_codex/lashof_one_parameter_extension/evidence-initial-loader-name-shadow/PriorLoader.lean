import Init
import RecenteredLocalAmbientExtension
import AmbientHomeomorphRestriction
import ParameterFibers
import TimeCoverAssembly
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
