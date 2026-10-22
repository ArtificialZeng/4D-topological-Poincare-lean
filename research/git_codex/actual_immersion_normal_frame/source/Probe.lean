import ImmersionFrameConsumers
import RawOriginalNoTripleConsumer
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n,ci) in env.constants.toList do
    if n.toString.toLower.contains "lens" && n.toString.toLower.contains "compact" then
      liftIO <| IO.println s!"FOUND {n}: {ci.type}"
#print axioms Poincare4D.ActualImmersionNormalFrame.immersionNormalFrameTarget_holds
#check Poincare4D.OriginalRawGenericWhitneyFilling.originalRawNoTripleConsumer
