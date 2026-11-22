import H345AuditR4

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let some idx := env.header.moduleNames.idxOf? `H345AuditR4 | throwError "Missing audit module"
  for n in env.header.moduleData[idx]!.constNames do
    let some ci := env.find? n | throwError "Missing audit declaration {n}"
    if ci.isUnsafe || ci.isPartial || ci.isAxiom || (Lean.Compiler.getImplementedBy? env n).isSome ||
        (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Prohibited audit declaration {n}"
  logInfo m!"Self-check passed for {env.header.moduleData[idx]!.constNames.size} audit declarations"
