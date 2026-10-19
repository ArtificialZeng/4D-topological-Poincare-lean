import FlatSourceOpenTransport
import FlatCollarGermCompression
import FlatCollarGermTransport
import OriginalCubicalHandleRestoration
import CubicalGridIncoming
import GridCellParameterization
import SquareIncomingFaces
import CubicalIncomingFaces
import GridProcessing
import CompactModelWindow
import ModelWindowSelfCompression
import NormalizedHandleExtension
import FixedFactorizationChartExtension
import FixedChartIncomingExtension
import FiniteFixedFactorizationCover
import FiniteParameterFamilyPasting
import GridStage
import SubordinateCubicalGrid
import FiniteGridHandleAssembly
import OriginalCubicalHandleBinding
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`FlatSourceOpenTransport,`FlatCollarGermCompression,`FlatCollarGermTransport,`OriginalCubicalHandleRestoration,`CubicalGridIncoming,`GridCellParameterization,`SquareIncomingFaces,`CubicalIncomingFaces,`GridProcessing,`CompactModelWindow,`ModelWindowSelfCompression,`NormalizedHandleExtension,`FixedFactorizationChartExtension,`FixedChartIncomingExtension,`FiniteFixedFactorizationCover,`FiniteParameterFamilyPasting,`GridStage,`SubordinateCubicalGrid,`FiniteGridHandleAssembly,`OriginalCubicalHandleBinding]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
