import IdealHoleC
import HoleCGeometry
import HoleCFibres
import HoleCFrontier
import HoleCIndex
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`HoleCharts, `HoleCWindows, `HoleCQuotient, `HoleCModel,
    `HoleCContinuity, `HoleCSmallness, `HoleCGeometry, `HoleCFibres, `HoleCFrontier, `HoleCIndex, `HoleCData, `HoleCFamily, `HoleCDisjoint, `HoleCEstimates,
    `HoleCClassCharts, `HoleCAlternativeTools, `HoleCAlternatives, `IdealHoleC]
  let mut found : Array Name := #[]
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  for m in owned do
    unless env.header.moduleNames.contains m do throwError "Missing owned module {m}"
    found := found.push m
  let mut count := 0
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    count := count + 1
  let some idx := env.getModuleIdxFor? (N ++ `idealHoleCTarget) | throwError "Missing frozen target"
  unless env.header.moduleNames[idx.toNat]! == `IdealStepThreeTarget do
    throwError "Frozen target has wrong module"
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let closure (a : Name) : CommandElabM (Array Name) := do
    let some b0 := body a | throwError "Missing body {a}"
    let mut acc := b0
    let mut todo := b0.filter (fun c => ownedNames.contains c && c != a)
    let mut done : Array Name := #[a]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => ownedNames.contains d && !done.contains d)
    return acc
  for (p, supplier, expectedModule) in #[
      (N ++ `holeC_pair_of_levelCriterion, `Poincare4D.RelLevelStages.relLevelPair_holds, `RelLevelPair),
      (N ++ `holeCModel_small_mod, `Poincare4D.PieceSmall.pieceSmall_holds, `PieceSmall),
      (N ++ `holeCModel_small_face, `Poincare4D.PieceSmall.pieceSmall_holds, `PieceSmall),
      (N ++ `holeCModel_all_iff, N ++ `branchWh_holds, `BranchWh),
      (N ++ `exists_holeCFactor, `Poincare4D.CompactQuotient.compactQuotient_holds, `CompactQuotient),
      (N ++ `exists_holeCQuotientChart, `Poincare4D.QuotientChart.quotientChart_holds, `QuotientChart)] do
    unless ownedNames.contains p do throwError "Owned enumeration misses {p}"
    let some sidx := env.getModuleIdxFor? supplier | throwError "Missing supplier {supplier}"
    unless env.header.moduleNames[sidx.toNat]! == expectedModule do
      throwError "Wrong module for supplier {supplier}"
    let acc ← closure p
    unless acc.contains supplier do throwError "{p} does not consume {supplier}"
  liftIO <| IO.println s!"OWNED_MODULES\t{found.size}\tCONSTANTS\t{count}"
  liftIO <| IO.println "HOLE_C_INFRASTRUCTURE_STD3_SAFE_AND_SUPPLIERS_PASS"

#print axioms Poincare4D.IdealDesign.holeC_pair_of_levelCriterion
#print axioms Poincare4D.IdealDesign.holeCModel_small_mod
#print axioms Poincare4D.IdealDesign.holeCFactor_radial_fibre
