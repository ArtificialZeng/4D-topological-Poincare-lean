import H3XReduction
import H3XNonVacuity
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[
    `H3XC2Ops, `H3XC2Gen, `H3XC4Algebra, `H3XStatementsR5, `H3XAuditT1,
    `H3XC3State, `H3XC3Assemble, `H3XReduction, `H3XNonVacuity]
  for mod in ownedModules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing {mod}"
    for n in env.header.moduleData[idx]!.constNames do
      let some ci := env.find? n | continue
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome ||
          (n.toString.splitOn "_unsafe_rec").length > 1 then
        liftIO <| IO.println s!"FLAG {mod} {n} ax={ci.isAxiom} unsafe={ci.isUnsafe} partial={ci.isPartial}"
