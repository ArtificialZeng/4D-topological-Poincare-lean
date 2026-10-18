import FinitePairFromSphere
import ActualFiniteStandardPair
import StandardNormalComparison
import ActualFiniteMarkedPair
import FinitePairTrace
import FiniteFamilyReplacement
import CappedChildrenReplacement
import ExplicitZeroChildComparison
import MarkedCappedChildren
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`FinitePairFromSphere, `ActualFiniteStandardPair, `StandardNormalComparison, `ActualFiniteMarkedPair, `FinitePairTrace, `FiniteFamilyReplacement, `CappedChildrenReplacement, `ExplicitZeroChildComparison, `MarkedCappedChildren]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}"
