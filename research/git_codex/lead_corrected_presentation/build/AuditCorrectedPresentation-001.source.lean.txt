import CorrectedCarrier
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`CorrectedPresentationTarget,`CorrectedRegions,`CorrectedQuotient,`CorrectedCarrier]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut owned : Array Name := #[]
  for moduleName in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == moduleName then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty owned module {moduleName}"
        owned := owned ++ names
    unless found do throwError "Missing owned module {moduleName}"
  for name in owned do
    let some ci := env.find? name | throwError "Missing owned declaration {name}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Disallowed owned declaration {name}"
    let axs ← collectAxioms name
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {name}: {axs}"
  for (name,moduleName) in #[
      (`Poincare4D.PlacementContractR3.SBDefiningData,`PlacementGeometryR3),
      (`Poincare4D.PlacementContractR3.FullHandle,`PlacementGeometryR3),
      (`Poincare4D.PlacementContractR3.rootMark,`CorrectedStageR3),
      (`Poincare4D.CassonDesignRealization.ArbitraryTree.actualRegions,
        `Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions),
      (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph,
        `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient),
      (`CassonDecompositionEnds.Regions.quotient_branch_fiber,
        `Poincare4D.Freedman.Casson.TreeRealization.NestedDecomposition),
      (`CassonDecompositionEnds.Regions.endHomeomorph,
        `Poincare4D.Freedman.Casson.TreeRealization.QuotientEnds),
      (`Poincare4D.BlockSpineInstances.blockSpine,`BlockSpineInstances),
      (`Poincare4D.FiniteSpinesAssembly.allNodeSpines,`FiniteSpinesInstances)] do
    let some idx := env.getModuleIdxFor? name | throwError "Missing frozen supplier {name}"
    unless env.header.moduleNames[idx.toNat]! == moduleName do throwError "Changed module provenance for {name}"
  let ns := `Poincare4D.CorrectedPresentation
  let targets : Array Name := #[`topologicalDataTarget,`quotientEndsTarget,`correctedUnionTarget,`rootMarkTarget]
  liftTermElabM do
    for target in targets do
      let targetName := ns ++ target
      let some (.defnInfo ti) := env.find? targetName | throwError "Missing frozen target {targetName}"
      unless ti.type == mkSort Level.zero do throwError "Target ceased to be Prop {targetName}"
      let theoremName := ns ++ Name.mkSimple (target.toString ++ "_holds")
      let some (.thmInfo ci) := env.find? theoremName | throwError "Missing terminal theorem {theoremName}"
      unless ← Lean.Meta.isDefEq ci.type (mkConst targetName) do throwError "Wrong exact target type {theoremName}"
  let a := `Poincare4D.CassonDesignRealization.ArbitraryTree
  let deps := #[(ns ++ `topologicalDataTarget_holds,a ++ `actualRegions),
    (ns ++ `topologicalDataTarget_holds,a ++ `region_nested),
    (ns ++ `topologicalDataTarget_holds,a ++ `region_layer_cover),
    (ns ++ `quotientEndsTarget_holds,`CassonDecompositionEnds.Regions.quotient_branch_fiber),
    (ns ++ `quotientEndsTarget_holds,`CassonDecompositionEnds.Regions.branchFiber_eq_connectedComponentIn),
    (ns ++ `quotientEndsTarget_holds,`CassonDecompositionEnds.Regions.endHomeomorph),
    (ns ++ `quotientEndsTarget_holds,`CassonDecompositionEnds.Regions.quotient_region_basis),
    (ns ++ `correctedUnionTarget_holds,a ++ `InfiniteCorrected.homeomorph),
    (ns ++ `correctedUnionTarget_holds,a ++ `InfiniteCorrected.homeomorph_block),
    (ns ++ `correctedUnionTarget_holds,a ++ `InfiniteCorrected.homeomorph_root_outer),
    (ns ++ `rootMarkTarget_holds,a ++ `rootOuter_not_mem_limit),
    (ns ++ `rootMarkTarget_holds,a ++ `quotient_rootOuter_injective),
    (ns ++ `accepted_block_witness,`Poincare4D.FiniteSpinesAssembly.allNodeSpines_block)]
  for (start,expected) in deps do
    let mut pending : Array Name := #[start]
    let mut seen : Array Name := #[]
    let mut found := false
    while !pending.isEmpty && !found do
      let name := pending.back!
      pending := pending.pop
      unless seen.contains name do
        seen := seen.push name
        let body ← match env.find? name with
          | some (.defnInfo ci) => pure ci.value
          | some (.thmInfo ci) => pure ci.value
          | _ => throwError "Missing dependency body {name}"
        for dep in body.getUsedConstants do
          if dep == expected then found := true
          if owned.contains dep && !seen.contains dep then
            match env.find? dep with
            | some (.defnInfo _) | some (.thmInfo _) => pending := pending.push dep
            | _ => pure ()
    unless found do throwError "Required supplier absent from {start}: {expected}"
  let some witness := env.find? (ns ++ `accepted_block_witness) | throwError "Missing accepted block witness equation"
  unless witness.type.getUsedConstants.contains `Poincare4D.BlockSpineInstances.blockSpine do
    throwError "Accepted blockSpine witness lost from the node comparison"
  liftIO <| IO.println s!"CORRECTED_PRESENTATION_ALL_OWNED_COUNT {owned.size}"
  liftIO <| IO.println "CORRECTED_PRESENTATION_EXACT_TYPE_STD3_PASS"
  for target in targets do
    liftIO <| IO.println s!"DELIVERED_THEOREM {ns ++ Name.mkSimple (target.toString ++ "_holds")}"

#print axioms Poincare4D.CorrectedPresentation.topologicalDataTarget_holds
#print axioms Poincare4D.CorrectedPresentation.quotientEndsTarget_holds
#print axioms Poincare4D.CorrectedPresentation.correctedUnionTarget_holds
#print axioms Poincare4D.CorrectedPresentation.rootMarkTarget_holds
