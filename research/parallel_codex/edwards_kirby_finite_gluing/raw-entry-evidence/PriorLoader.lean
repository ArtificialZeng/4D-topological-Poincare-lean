import Init
import Poincare4D.Freedman.Smoothing.Microbundle.ParametricOpenEmbedding
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval
import CompactEmbeddingFamily
import IndexTwoDeformation
import ClosedExtensionFamily
import Mathlib.Analysis.Normed.Module.Connected
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
