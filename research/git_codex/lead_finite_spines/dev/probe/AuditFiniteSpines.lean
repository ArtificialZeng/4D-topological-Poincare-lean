import FiniteSpinesInstances
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`FiniteSpinesTarget, `SpineRestrictions, `GeneratorPositive, `FiniteSpinesInstances]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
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
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do throwError "Nonstandard axioms for {name}: {axioms}"
  for (name,moduleName) in #[
      (`Poincare4D.PlacementContractR2.FiniteSpines,`PlacementGeometryR2),
      (`Poincare4D.PlacementContractR2.connecting,`PlacementGeometryR2),
      (`Poincare4D.PlacementContractR2.lowerSpine,`PlacementGeometryR2),
      (`Poincare4D.PlacementContract.BlockSpine,`PlacementGeometry),
      (`Poincare4D.PlacementContract.SpineData,`PlacementGeometry),
      (`Poincare4D.PlacementContract.generatorCircle,`PlacementGeometry),
      (`Poincare4D.PlacementContract.blockIn,`PlacementGeometry),
      (`Poincare4D.BlockSpineInstances.blockSpine,`BlockSpineInstances)] do
    let some i := env.getModuleIdxFor? name | throwError "Missing frozen supplier {name}"
    unless env.header.moduleNames[i.toNat]! == moduleName do throwError "Changed provenance for {name}"
  let ns := `Poincare4D.FiniteSpinesAssembly
  let targets : Array Name := #[`generatorPositiveTarget, `finiteSpinesTarget,
    `allNodeSpinesTarget, `coherentSpinesTarget]
  liftTermElabM do
    for target in targets do
      let targetName := ns ++ target
      let some (.defnInfo targetInfo) := env.find? targetName | throwError "Missing frozen Prop {targetName}"
      unless targetInfo.type == mkSort Level.zero do throwError "Target ceased to be Prop {targetName}"
      let theoremName := ns ++ Name.mkSimple (target.toString ++ "_holds")
      let some (.thmInfo theoremInfo) := env.find? theoremName | throwError "Missing terminal theorem {theoremName}"
      unless ← Lean.Meta.isDefEq theoremInfo.type (mkConst targetName) do
        throwError "Wrong exact theorem type {theoremName}"
  let dependencies := #[(ns ++ `allNodeSpines, `Poincare4D.BlockSpineInstances.blockSpine),
    (ns ++ `finiteSpinesTarget_holds, `Poincare4D.BlockSpineInstances.blockSpine),
    (ns ++ `allNodeSpinesTarget_holds, `Poincare4D.BlockSpineInstances.blockSpine),
    (ns ++ `coherentSpinesTarget_holds, `Poincare4D.BlockSpineInstances.blockSpine),
    (ns ++ `generatorPositiveTarget_holds, `Poincare4D.FiniteKinkGeneratorTubes.tube_mem_boundary),
    (ns ++ `finiteSpines, ns ++ `allNodeSpines),
    (ns ++ `finiteSpines, ns ++ `restrictSpines),
    (ns ++ `allNodeSpines, ns ++ `generatorEdge),
    (ns ++ `generatorEdge, ns ++ `positiveTube)]
  for (start,expected) in dependencies do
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
  liftTermElabM do
    let expectedAll ← Lean.Elab.Term.elabType (← `(∀ T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree,
      Poincare4D.PlacementContract.SpineData T))
    let expectedFinite ← Lean.Elab.Term.elabType (← `(∀ (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree) (m : ℕ),
      Poincare4D.PlacementContractR2.FiniteSpines T m))
    for (name,expected) in #[(ns ++ `allNodeSpines,expectedAll),(ns ++ `finiteSpines,expectedFinite)] do
      let some ci := env.find? name | throwError "Missing canonical producer {name}"
      unless ← Lean.Meta.isDefEq ci.type expected do throwError "Wrong producer type {name}"
  liftIO <| IO.println s!"FINITE_SPINES_ALL_OWNED_COUNT {owned.size}"
  liftIO <| IO.println "FINITE_SPINES_EXACT_TYPE_STD3_BLOCKSPINE_PASS"
  for target in targets do
    liftIO <| IO.println s!"DELIVERED_THEOREM {ns ++ Name.mkSimple (target.toString ++ "_holds")}"

#print axioms Poincare4D.FiniteSpinesAssembly.generatorPositiveTarget_holds
#print axioms Poincare4D.FiniteSpinesAssembly.finiteSpinesTarget_holds
#print axioms Poincare4D.FiniteSpinesAssembly.allNodeSpinesTarget_holds
#print axioms Poincare4D.FiniteSpinesAssembly.coherentSpinesTarget_holds
