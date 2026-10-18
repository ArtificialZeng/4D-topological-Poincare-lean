import Init
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OriginalCubeDeformation
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OriginalHandleDeformation
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.IndexTwoDeformation
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OriginalIndexThreeDeformation
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.TopIndexHandleDeformation
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.HandleSourceReparametrization
import ClosedExtensionFamily
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for owner in env.header.moduleNames do IO.println s!"LOAD\t{owner}\t{← findOLean owner}"
