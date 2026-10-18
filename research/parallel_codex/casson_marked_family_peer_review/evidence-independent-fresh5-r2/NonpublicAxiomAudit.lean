import FinitePairTrace
import FiniteFamilyReplacement
import CappedChildrenReplacement
import ExplicitZeroChildComparison
import MarkedCappedChildren
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`FinitePairTrace, `FiniteFamilyReplacement, `CappedChildrenReplacement, `ExplicitZeroChildComparison, `MarkedCappedChildren]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m && (n.isInternalDetail || isPrivateName n) then
        let axioms ← collectAxioms n
        unless axioms.all (allowed.contains ·) do throwError "Disallowed axioms for {n}: {axioms}"
        liftIO <| IO.println s!"AXIOM\t{n}\t{axioms.toList}"
