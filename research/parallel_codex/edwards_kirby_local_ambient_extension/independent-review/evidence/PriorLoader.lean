import CompactIsotopyImage
import FiniteCompactDeformation
import Init
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Sets.Opens
import SourceReparametrization
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
