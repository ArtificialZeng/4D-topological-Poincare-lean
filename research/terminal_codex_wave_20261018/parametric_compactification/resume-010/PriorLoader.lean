import ClosedExtensionFamily
import CompactEmbeddingFamily
import IndexTwoDeformation
import Init
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval
import Poincare4D.Freedman.Smoothing.Microbundle.ParametricOpenEmbedding
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
