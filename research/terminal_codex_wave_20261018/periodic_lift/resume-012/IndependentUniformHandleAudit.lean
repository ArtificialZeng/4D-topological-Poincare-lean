import RectangularHandleGeometry
import EmbeddingCoordinates
import LocalHandleContract
import ZeroHandleAdapter
import OneHandleAdapter
import TwoHandleAdapter
import ThreeHandleAdapter
import TopHandleAdapter
import AllLocalHandles
import UniformRawEntry
import ProtectedHandleNeighborhood
import UniformSourceReparametrization
import UniformHandleAddition
import ActualUniformHandleStep
import ProtectedUniformHandleStep
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for owner in env.header.moduleNames do IO.println s!"LOAD\t{owner}\t{← findOLean owner}"
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[`RectangularHandleGeometry, `EmbeddingCoordinates, `LocalHandleContract, `ZeroHandleAdapter, `OneHandleAdapter, `TwoHandleAdapter, `ThreeHandleAdapter, `TopHandleAdapter, `AllLocalHandles, `UniformRawEntry, `ProtectedHandleNeighborhood, `UniformSourceReparametrization, `UniformHandleAddition, `ActualUniformHandleStep, `ProtectedUniformHandleStep]
  let mut count : Nat := 0
  for (name,info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index.toNat]!
      if targets.contains owner then
        let impl := (Lean.Compiler.getImplementedBy? env name).isSome
        if info.isAxiom || info.isUnsafe || info.isPartial || impl then
          throwError "Rejected declaration {name}"
        let axioms ← collectAxioms name
        unless axioms.all allowed.contains do throwError "Disallowed axioms {name}: {axioms}"
        count := count + 1
        liftIO <| IO.println s!"OWNED\t{owner}\t{name}\t{isPrivateName name}\t{name.isInternalDetail}\t{info.isAxiom}\t{info.isUnsafe}\t{info.isPartial}\t{impl}\t{axioms}"
  unless count > 0 do throwError "Empty ownership census"
  liftIO <| IO.println s!"TOTAL\t{count}"
#check EdwardsKirbyUniformHandle.exists_uniform_local_deformation
#check EdwardsKirbyUniformHandle.exists_original_raw_entry
#check EdwardsKirbyUniformHandle.sourceReparametrization_formula
#check EdwardsKirbyUniformHandle.exists_uniform_handle_addition
#check EdwardsKirbyUniformHandle.exists_actual_uniform_handle_step
#check EdwardsKirbyUniformHandle.exists_protected_uniform_handle_step
