import BoundaryModelCrossing
import BoundarySquareCoordinates
import BentModelRead
import BoundaryHandleAttachment
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`BoundaryModelCrossing, `BoundarySquareCoordinates, `BentModelRead, `BoundaryHandleAttachment]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axioms ← collectAxioms n
        unless axioms.all (allowed.contains ·) do throwError "Disallowed axioms for {n}: {axioms}"
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axioms.toList}"
