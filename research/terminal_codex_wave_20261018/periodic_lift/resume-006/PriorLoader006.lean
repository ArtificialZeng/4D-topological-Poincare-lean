import RadialFixedExterior
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricRadialCompactification
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricAlexander
import Mathlib.Topology.Piecewise
import Mathlib.Topology.UnitInterval
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for name in env.header.moduleNames do
    let file ← liftIO <| findOLean name
    rows := rows.push <| Json.mkObj [("module", toJson name.toString),
      ("selected_path", toJson file.toString)]
  liftIO <| IO.FS.writeFile
    "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/periodic_lift/resume-006/prior-loader-paths.json"
    ((Json.arr rows).pretty ++ "\n")
