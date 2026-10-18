import Init
import Poincare4D.Freedman.Smoothing.Microbundle.ParametricOpenEmbedding
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
