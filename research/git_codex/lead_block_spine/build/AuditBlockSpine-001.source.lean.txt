import BlockSpineInstances
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`ZeroGeometry, `ZeroCoordinates, `ZeroBijective, `ZeroRelative,
    `PositiveGeometry, `SpineCandidate, `LocalCylinder, `LocalCylinderInjective,
    `LocalCylinderCover, `ActualLocalCylinder, `ActualCoreMembership, `CylinderPieces,
    `CylinderSurjective, `CylinderInjective, `SpineRelative, `BlockSpineInstances]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty delivered module {m}"
        owned := owned ++ names
    unless found do throwError "Missing delivered module {m}"
  for name in owned do
    let some ci := env.find? name | throwError "Missing owned declaration {name}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Disallowed owned declaration {name}"
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do throwError "Nonstandard axioms for {name}: {axioms}"
  let original := `Poincare4D.PlacementContract.BlockSpine
  let some moduleIdx := env.getModuleIdxFor? original | throwError "Missing frozen BlockSpine"
  unless env.header.moduleNames[moduleIdx.toNat]! == `PlacementGeometry do
    throwError "BlockSpine provenance changed"
  let instances : Array Name := #[`Poincare4D.BlockSpineInstances.blockSpineZero,
    `Poincare4D.BlockSpineInstances.blockSpineOne, `Poincare4D.BlockSpineInstances.blockSpine]
  liftTermElabM do
    let expectations ← (#[(← `(∀ s : Fin 0 → Bool, Poincare4D.PlacementContract.BlockSpine s)),
      (← `(∀ s : Fin 1 → Bool, Poincare4D.PlacementContract.BlockSpine s)),
      (← `(∀ {n : ℕ} (s : Fin n → Bool), Poincare4D.PlacementContract.BlockSpine s))]).mapM
        fun stx => Lean.Elab.Term.elabType stx
    for i in [0:instances.size] do
      let name := instances[i]!
      let some ci := env.find? name | throwError "Missing delivered instance {name}"
      unless ← Lean.Meta.isDefEq ci.type expectations[i]! do
        throwError "Wrong exact type for {name}"
      Lean.Meta.forallTelescope ci.type fun args body => do
        unless body.getAppFn == mkConst original do throwError "Wrong conclusion head for {name}"
        unless body.getAppArgs.back! == args.back! do throwError "Wrong sign argument for {name}"
  liftIO <| IO.println s!"BLOCK_SPINE_ALL_OWNED_COUNT {owned.size}"
  liftIO <| IO.println "BLOCK_SPINE_EXACT_TYPE_STD3_PASS"
  for name in instances do
    liftIO <| IO.println s!"DELIVERED_INSTANCE {name}"

#print axioms Poincare4D.BlockSpineInstances.blockSpineZero
#print axioms Poincare4D.BlockSpineInstances.blockSpineOne
#print axioms Poincare4D.BlockSpineInstances.blockSpine
