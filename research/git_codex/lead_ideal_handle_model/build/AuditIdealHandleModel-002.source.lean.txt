import IdealHandleTargets
import IdealHandleRelationSanity
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealHandleModel
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealHandleModel, `IdealHandleDecomposition,
    `IdealHandleTargets, `IdealHandleSanity, `IdealHandleRelationSanity]
  let mut names : Array Name := #[]
  let mut found : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if owned.contains env.header.moduleNames[i]! then
      found := found.push env.header.moduleNames[i]!
      names := names ++ env.header.moduleData[i]!.constNames
  unless owned.all found.contains do throwError "Missing owned module: {found}"
  for n in names do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
  for t in #[`idealTheorem81Target, `annularSaturationTarget, `typeIIIFlatTarget,
      `handleQuotientTopologyTarget, `majorantOpenRestrictionTarget, `majorantTransportTarget,
      `ambientManifoldTarget, `annularCollarGluingTarget, `singleFlatCellCompletionTarget, `idealTheorem81ReductionTarget] do
    let n := N ++ t
    let some (.defnInfo ci) := env.find? n | throwError "Target is not a definition: {n}"
    unless ci.type == mkSort Level.zero do throwError "Target is not Prop: {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing target module {n}"
    unless env.header.moduleNames[idx.toNat]! == `IdealHandleTargets do
      throwError "Wrong target provenance {n}"
  for t in #[`chart_injective, `isOpenMap_chart, `chart_range, `typeIII_nonempty, `annular_nonempty,
      `typeIII_disjoint_tube, `handle_cover, `typeIII_exact_element] do
    let n := N ++ t
    let some (.thmInfo _) := env.find? n | throwError "Missing sanity theorem {n}"
    unless names.contains n do throwError "Sanity theorem not owned: {n}"
  liftIO <| IO.println s!"OWNED_CONSTANTS {names.size}"
  liftIO <| IO.println "IDEAL_HANDLE_DEFINITIONS_AND_SANITY_STD3_PASS"

#print axioms Poincare4D.IdealHandleModel.chart_injective
#print axioms Poincare4D.IdealHandleModel.isOpenMap_chart
#print axioms Poincare4D.IdealHandleModel.typeIII_exact_element
