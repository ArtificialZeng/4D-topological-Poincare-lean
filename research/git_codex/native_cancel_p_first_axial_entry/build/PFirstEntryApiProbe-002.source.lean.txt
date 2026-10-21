import NativePFirstAxialEntryTarget
import Lean
open Set Filter DifferentialGeometry.Topology
#check @Icc_subset_of_isClosed_of_step
#check @Set.Icc_subset_of_isClosed_of_step
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in #[`Set.Icc_subset_of_isClosed_of_step, `Icc_subset_of_isClosed_of_step] do
    if let some idx := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"API_SOURCE\t{n}\t{env.header.moduleNames[idx.toNat]!}"
