import FixedChartIncomingExtension
import FiniteFixedFactorizationCover
import SubordinateCubicalGrid
import CubicalGridIncoming
import GridCellParameterization
import SquareIncomingFaces
import CubicalIncomingFaces
import ModelWindowSelfCompression
import FixedFactorizationChartExtension
import FiniteParameterFamilyPasting
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
