import ConnectedWhitneyMove
import R34IntersectionDefs
import R34ZeroNegligible
import MarkedCassonMove
import GroupRingSignPairingTarget
import Lean
open Lean Elab Command
elab "#names " ms:ident* : command => do
  let env ← getEnv
  for m in ms do
    let some idx := env.getModuleIdx? m.getId | throwError "no module {m.getId}"
    let mut out : Array String := #[]
    for (n, ci) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx && !n.isInternalDetail then
        match ci with
        | .thmInfo _ | .defnInfo _ | .inductInfo _ =>
          if !(n.toString.endsWith "rec" || n.toString.endsWith "casesOn" || n.toString.endsWith "recOn"|| n.toString.endsWith "noConfusion"|| n.toString.endsWith "noConfusionType" || n.toString.endsWith "injEq" || n.toString.endsWith "sizeOf_spec"|| n.toString.endsWith ".inj" || n.toString.endsWith "ctorIdx") && ci.type.isProp || !ci.isTheorem && n.components.length ≤ 3 then out := out.push n.toString
        | _ => pure ()
    logInfo m!"{m.getId}: {out.qsort (· < ·) |>.toList.take 30}"
#names ConnectedWhitneyMove R34IntersectionDefs MarkedCassonMove GroupRingSignPairingTarget
