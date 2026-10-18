import FiniteMarkedPairBase
import LocalizedKinkBlocks
import LocalizedParentEmbedding
import ParentBlockDecomposition
import LocalizedFilledBlocks
import FilledBlockDecomposition
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods : Array Name := #[`FiniteMarkedPairBase, `LocalizedKinkBlocks, `LocalizedParentEmbedding, `ParentBlockDecomposition, `LocalizedFilledBlocks, `FilledBlockDecomposition]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if mods.contains m then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
