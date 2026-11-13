import ConnectedWhitneyMove
import R34IntersectionDefs
import MarkedCassonMove
import Lean
open Lean Elab Command
elab "#names " ms:ident* : command => do
  let env ← getEnv
  for m in ms do
    let some idx := env.getModuleIdx? m.getId | throwError "no module {m.getId}"
    let out := env.constants.fold (init := (#[] : Array String)) fun acc n _ =>
      if env.getModuleIdxFor? n == some idx && n.components.length ≤ 3 && !n.isInternal then acc.push n.toString else acc
    logInfo m!"{m.getId} ({out.size}): {out.qsort (· < ·) |>.toList.take 40}"
#names ConnectedWhitneyMove R34IntersectionDefs MarkedCassonMove
