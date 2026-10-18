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
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[`RectangularHandleGeometry, `EmbeddingCoordinates, `LocalHandleContract, `ZeroHandleAdapter, `OneHandleAdapter, `TwoHandleAdapter, `ThreeHandleAdapter, `TopHandleAdapter, `AllLocalHandles, `UniformRawEntry, `ProtectedHandleNeighborhood, `UniformSourceReparametrization, `UniformHandleAddition, `ActualUniformHandleStep, `ProtectedUniformHandleStep]
  for (n, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if targets.contains env.header.moduleNames[i.toNat]! then
        if info.isAxiom then throwError "Own axiom {n}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{env.header.moduleNames[i.toNat]!}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
