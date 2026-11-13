import SpinesR3Instances
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[`SpinesR3Target, `SpinesR3Instances]
  let mut owned : Array Name := #[]
  for moduleName in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == moduleName then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "EMPTY_OWNED_MODULE {moduleName}"
        owned := owned ++ names
    unless found do throwError "MISSING_OWNED_MODULE {moduleName}"
  if owned.isEmpty then throwError "VACUOUS_AUDIT"
  for name in owned do
    let some ci := env.find? name | throwError "UNKNOWN_OWNED_CONSTANT {name}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "DISALLOWED_OWNED_CONSTANT {name}"
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do throwError "NONSTANDARD_OWNED_AXIOMS {name}: {axioms}"
    liftIO <| IO.println s!"OWNED_SAFE_STD3 {name}"
  for (name,moduleName) in #[
      (`Poincare4D.PlacementContractR3.Spines,`CorrectedStageR3),
      (`Poincare4D.PlacementContractR3.connecting,`CorrectedStageR3),
      (`Poincare4D.PlacementContractR3.generatorCircle,`CorrectedStageR3),
      (`Poincare4D.PlacementContractR3.GeometricTower.spines,`PlacementGeometryR3),
      (`Poincare4D.PlacementContractR3.SBDefiningData.spines,`PlacementGeometryR3),
      (`Poincare4D.PlacementContractR3.spinesOfEdges,`PlacementSuppliersR3),
      (`Poincare4D.BlockSpineInstances.blockSpine,`BlockSpineInstances),
      (`Poincare4D.FiniteSpinesAssembly.finiteSpines,`FiniteSpinesInstances)] do
    let some i := env.getModuleIdxFor? name | throwError "MISSING_FROZEN_CONSTANT {name}"
    unless env.header.moduleNames[i.toNat]! == moduleName do
      throwError "CHANGED_FROZEN_PROVENANCE {name}"
  let ns := `Poincare4D.SpinesR3Assembly
  liftTermElabM do
    let some (.defnInfo target) := env.find? (ns ++ `spinesR3Target) |
      throwError "MISSING_FROZEN_TARGET"
    unless target.type == mkSort Level.zero do throwError "TARGET_NOT_PROP"
    let exactTarget ← Lean.Elab.Term.elabType (← `(∀
      (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree) (m : ℕ),
      Nonempty (Poincare4D.PlacementContractR3.Spines T m)))
    unless ← Lean.Meta.isDefEq target.value exactTarget do throwError "WEAKENED_TARGET"
    let exactProducer ← Lean.Elab.Term.elabType (← `(∀
      (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree) (m : ℕ),
      Poincare4D.PlacementContractR3.Spines T m))
    let exactGeometricField ← Lean.Elab.Term.elabType (← `(∀
      (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree) (m : ℕ),
      Poincare4D.PlacementContractR3.GeometricTower T m →
      Poincare4D.PlacementContractR3.Spines T m))
    let exactDefiningField ← Lean.Elab.Term.elabType (← `(∀
      (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree),
      Poincare4D.PlacementContractR3.SBDefiningData T →
      Poincare4D.PlacementContractR3.Spines T 5))
    for (name,expected) in #[
        (ns ++ `finiteSpines,exactProducer),
        (ns ++ `spinesR3Target_holds,mkConst (ns ++ `spinesR3Target)),
        (`Poincare4D.PlacementContractR3.GeometricTower.spines,exactGeometricField),
        (`Poincare4D.PlacementContractR3.SBDefiningData.spines,exactDefiningField)] do
      let some ci := env.find? name | throwError "MISSING_EXACT_TYPE_ROOT {name}"
      unless ← Lean.Meta.isDefEq ci.type expected do throwError "WRONG_EXACT_TYPE {name}"
  liftIO <| IO.println "EXACT_R3_TARGET_PRODUCER_AND_BOTH_CONTRACT_FIELDS_PASS"
  let required : Array Name := #[
    `Poincare4D.BlockSpineInstances.blockSpine,
    `Poincare4D.FiniteSpinesAssembly.finiteSpines,
    ns ++ `generatorCircle_eq_original]
  -- Walk EACH owned root, including any private/generated declarations. Unlike
  -- collectAxioms, every referenced constant must actually exist in this env.
  for root in owned do
    let mut pending : Array Name := #[root]
    let mut seen : Std.HashSet Name := {}
    let mut ax : Std.HashSet Name := {}
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      unless seen.contains name do
        seen := seen.insert name
        let some ci := env.find? name | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {root}: {name}"
        if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_PARTIAL_IN_CLOSURE {root}: {name}"
        if ci.isAxiom then
          unless allowed.contains name do throwError "NONSTANDARD_CLOSURE_AXIOM {root}: {name}"
          ax := ax.insert name
        pending := pending ++ ci.type.getUsedConstants
        if let some value := ci.value? (allowOpaque := true) then
          pending := pending ++ value.getUsedConstants
        match ci with
        | .inductInfo v => pending := pending ++ v.ctors.toArray
        | .recInfo v =>
          for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
        | _ => pure ()
    if root == ns ++ `finiteSpines || root == ns ++ `spinesR3Target_holds then
      for dependency in required do
        unless seen.contains dependency do throwError "MISSING_SUPPLIER_EDGE {root}: {dependency}"
    liftIO <| IO.println s!"THROWING_CLOSURE_PASS root={root} constants={seen.size} axioms={ax.size}"
  liftIO <| IO.println s!"SPINES_R3_AUDIT_PASS owned={owned.size}"

#print axioms Poincare4D.SpinesR3Assembly.spinesR3Target_holds
