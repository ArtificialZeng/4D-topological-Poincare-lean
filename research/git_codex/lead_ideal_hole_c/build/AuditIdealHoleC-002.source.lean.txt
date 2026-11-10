import AuditHoleCInfrastructure
import Lean

/- Exact frozen target, ownership, safety, axiom closure and supplier-dependency gate. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let p := N ++ `idealHoleC_holds
  let target := N ++ `idealHoleCTarget
  let owned : Array Name := #[`HoleCharts, `HoleCWindows, `HoleCQuotient, `HoleCModel,
    `HoleCContinuity, `HoleCSmallness, `HoleCGeometry, `HoleCFibres, `HoleCFrontier, `HoleCIndex, `HoleCData, `HoleCFamily, `HoleCDisjoint, `HoleCEstimates,
    `HoleCClassCharts, `HoleCAlternativeTools, `HoleCAlternatives, `IdealHoleC]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  for m in owned do
    unless env.header.moduleNames.contains m do throwError "Missing owned module {m}"
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
  let some tidx := env.getModuleIdxFor? target | throwError "Missing frozen target"
  unless env.header.moduleNames[tidx.toNat]! == `IdealStepThreeTarget do
    throwError "Frozen target has wrong module"
  let some ci := env.find? p | throwError "Missing exact proof {p}; conditional infrastructure is insufficient"
  unless ci.type == mkConst target do throwError "{p} does not have exactly the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses {p}"
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let some b0 := body p | throwError "Missing proof body {p}"
  let mut acc := b0
  let mut todo := b0.filter (fun c => ownedNames.contains c && c != p)
  let mut done : Array Name := #[p]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if done.contains c then continue
    done := done.push c
    if let some bc := body c then
      acc := acc ++ bc
      todo := todo ++ bc.filter (fun d => ownedNames.contains d && !done.contains d)
  let supplier := `Poincare4D.RelLevelStages.relLevelPair_holds
  let some sidx := env.getModuleIdxFor? supplier | throwError "Missing level criterion supplier"
  unless env.header.moduleNames[sidx.toNat]! == `RelLevelPair do throwError "Level criterion supplier replaced"
  unless acc.contains supplier do throwError "{p} does not consume {supplier}"
  liftIO <| IO.println "IDEAL_HOLE_C_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealHoleC_holds
