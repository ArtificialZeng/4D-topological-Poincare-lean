import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import Init
import Mathlib.Topology.Connected.Clopen
import MultiCoordinateBlock
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CompactEmbeddingFamily
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
