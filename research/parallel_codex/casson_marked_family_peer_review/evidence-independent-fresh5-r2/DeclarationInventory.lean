import FinitePairTrace
import FiniteFamilyReplacement
import CappedChildrenReplacement
import ExplicitZeroChildComparison
import MarkedCappedChildren
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`FinitePairTrace, `FiniteFamilyReplacement, `CappedChildrenReplacement, `ExplicitZeroChildComparison, `MarkedCappedChildren]
  liftIO do
    let sp ← searchPathRef.get
    IO.println s!"SEARCHPATH\t{sp}"
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}"
