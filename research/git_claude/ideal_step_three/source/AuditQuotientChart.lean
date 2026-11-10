import QuotientChart
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.QuotientChart
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`QuotientChartTarget, `QuotientChart]
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  let mut count := 0
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    count := count + 1
  let p := N ++ `quotientChart_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `quotientChartTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  let some tidx := env.getModuleIdxFor? (N ++ `quotientChartTarget) | throwError "Missing target"
  unless env.header.moduleNames[tidx.toNat]! == `QuotientChartTarget do throwError "Target not in the frozen module"
  for m in env.header.moduleNames do
    unless m == `QuotientChartTarget || m == `QuotientChart || m == `AuditQuotientChart || m.getRoot == `Mathlib ||
        m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean || m.getRoot == `Batteries ||
        m.getRoot == `Aesop || m.getRoot == `Qq || m.getRoot == `ProofWidgets || m.getRoot == `Plausible ||
        m.getRoot == `LeanSearchClient || m.getRoot == `ImportGraph || m.getRoot == `Lake || m.getRoot == `Archive ||
        m.getRoot == `Counterexamples || m.getRoot == `Cli do
      throwError "Unexpected import: {m}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "QUOTIENT_CHART_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.QuotientChart.quotientChart_holds
