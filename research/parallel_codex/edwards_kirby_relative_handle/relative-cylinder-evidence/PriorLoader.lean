import CylinderInteriorOpen
import CylinderTorusHomeomorph
import HandleCollarStraightening
import Init
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
