import HandleQuotientTopology
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealHandleModel
  let owned : Array Name := #[`HandleKernel, `HandleEnds, `HandleCompactGeometry,
    `HandleCompactRelation, `HandleMetricQuotient, `HandleAnnularComparison, `HandleQuotientTopology]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  let mut found : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if owned.contains env.header.moduleNames[i]! then
      found := found.push env.header.moduleNames[i]!
      names := names ++ env.header.moduleData[i]!.constNames
  unless owned.all found.contains do throwError "Missing owned module: {found}"
  for n in names do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
  let target := N ++ `handleQuotientTopologyTarget
  let proof := N ++ `handleQuotientTopology_holds
  let some tidx := env.getModuleIdxFor? target | throwError "Missing frozen target"
  unless env.header.moduleNames[tidx.toNat]! == `IdealHandleTargets do
    throwError "Target replaced: wrong module"
  let some (.thmInfo ci) := env.find? proof | throwError "Missing proof theorem"
  unless ci.type == mkConst target do throwError "Proof does not have EXACT frozen type"
  unless names.contains proof do throwError "Owned enumeration misses proof"
  -- Follow every owned auxiliary to check substantive supplier consumption.
  let mut todo := ci.value.getUsedConstants
  let mut seen : Array Name := #[]
  let mut all := todo
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.push n
    if !names.contains n then continue
    let body := match env.find? n with
      | some (.thmInfo c) => c.value.getUsedConstants
      | some (.defnInfo c) => c.value.getUsedConstants
      | _ => #[]
    all := all ++ body
    todo := todo ++ body
  for (supplier, moduleName) in #[
      (`Poincare4D.IdealWholeModel.supported_metrizable, `SupportedQuotientTopology),
      (`Poincare4D.IdealWholeModel.quotient_comparison, `QuotientComparison),
      (`Poincare4D.IdealWholeModel.idealAmbientRelation_holds, `IdealAmbientRelation)] do
    unless all.contains supplier do throwError "Missing consumed supplier: {supplier}"
    let some idx := env.getModuleIdxFor? supplier | throwError "Missing supplier module"
    unless env.header.moduleNames[idx.toNat]! == moduleName do throwError "Supplier replaced"
  liftIO <| IO.println s!"OWNED_CONSTANTS {names.size}"
  liftIO <| IO.println "HANDLE_QUOTIENT_TOPOLOGY_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealHandleModel.handleQuotientTopology_holds
