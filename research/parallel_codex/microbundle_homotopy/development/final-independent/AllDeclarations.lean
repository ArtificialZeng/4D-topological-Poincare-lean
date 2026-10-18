import MicrobundlePullback
import IntervalLocalTriviality
import LocallyFiniteGermPasting
import BundleMapRepresentatives
import BundleRetractionLift
import PullbackBundleMaps
import ParametricOpenEmbedding
import BundleMapLocalEquivalence
import HalfIntervalTriviality
import IntervalTriviality
import IntervalRaiseLift
import IntervalLiftConsumer
import LocallyFiniteLiftComposition
import SubordinateMaxFunctions
import LocallyFiniteControlCover
import GlobalIntervalLift
import MicrobundleHomotopy
import ActualMilnorConsumer

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[`MicrobundlePullback, `IntervalLocalTriviality, `LocallyFiniteGermPasting, `BundleMapRepresentatives, `BundleRetractionLift, `PullbackBundleMaps, `ParametricOpenEmbedding, `BundleMapLocalEquivalence, `HalfIntervalTriviality, `IntervalTriviality, `IntervalRaiseLift, `IntervalLiftConsumer, `LocallyFiniteLiftComposition, `SubordinateMaxFunctions, `LocallyFiniteControlCover, `GlobalIntervalLift, `MicrobundleHomotopy, `ActualMilnorConsumer]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
