import R10FSanity
import R10FSourceChecks
import Lean
open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  for m in #[`R10FLeaves, `R10FCapped, `R10FFrame,
      `R10FModelFrame, `R10FNormalization, `R10FSanity, `R10FSourceChecks] do
    let some idx := env.getModuleIdx? m | throwError "Missing {m}"
    let data := env.header.moduleData[idx.toNat]!
    for n in data.constNames do
      if let some actual := env.getModuleIdxFor? n then
        if actual.toNat != idx.toNat then
          logInfo m!"{m}: {n} also supplied by {env.header.moduleNames[actual.toNat]!}"
