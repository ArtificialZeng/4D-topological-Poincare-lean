import AlphaPlane
import CylinderCentralAgreement
import HandleCollarStraightening
import Init
import RelativeCylinderTorus
import SmallTorusLift
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
