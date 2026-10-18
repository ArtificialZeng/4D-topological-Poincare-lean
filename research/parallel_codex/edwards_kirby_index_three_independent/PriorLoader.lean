import AlphaPlane
import CylinderCentralAgreement
import CylinderTorusHomeomorph
import Init
import MultiCoordinateSupportedFamily
import SmallTorusLift
import TwoSideDoubling
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
