import OriginalRealizationTerminal
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.TopChainTerminal
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalRealizationTerminalTarget, `OriginalRealizationTerminal]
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
  let p := N ++ `originalRealizationTerminal_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `originalRealizationTerminalTarget) [mkLevelParam `u] do
    throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations: pinned where the module is fixed by this task, printed otherwise
  for (n, m) in #[
      (`Poincare4D.UniverseTopologicalReduction.poincare4d_of_type0, `PoincareUniverseLift),
      (`Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition,
        `OriginalCountableMorseDecomposition),
      (`Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization, `OriginalCountableMorseDecomposition),
      (`Poincare4D.CompactBlockStage.actualBlockProductCore, `CompactBlockStageConsumer)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing consumed declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  for n in #[`Poincare4D.ActualProductConsumer.endRespectingProduct_of_unmarked,
      `Poincare4D.ActualProductConsumer.capToBaseOfProduct,
      `Poincare4D.nonempty_homeomorph_sphere_of_euclidean_puncture,
      `Poincare4D.CompactBlockStage.ActualCompactBlockCharts,
      `Poincare4D.ProperCobordism.CappedCylinder] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing consumed declaration: {n}"
    if ownedNames.contains n then throwError "Consumed declaration is owned: {n}"
    liftIO <| IO.println s!"MODULE\t{n}\t{env.header.moduleNames[idx.toNat]!}"
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let uses (a b : Name) : CommandElabM Unit := do
    let some b0 := body a | throwError "Missing body {a}"
    let mut acc := b0
    let mut todo := b0.filter (fun c => a.isPrefixOf c && c != a)
    let mut done : Array Name := #[a]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => a.isPrefixOf d && !done.contains d)
    unless acc.contains b do throwError "{a} does not consume {b}"
  uses (N ++ `terminal_of_ownProduct) `Poincare4D.UniverseTopologicalReduction.poincare4d_of_type0
  uses (N ++ `terminal_of_ownProduct)
    `Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition
  uses (N ++ `terminal_of_ownProduct) `Poincare4D.ActualProductConsumer.endRespectingProduct_of_unmarked
  uses (N ++ `terminal_of_ownProduct) `Poincare4D.ActualProductConsumer.capToBaseOfProduct
  uses (N ++ `terminal_of_ownProduct) `Poincare4D.nonempty_homeomorph_sphere_of_euclidean_puncture
  uses (N ++ `ownProduct_of_blockCharts) `Poincare4D.CompactBlockStage.actualBlockProductCore
  uses (N ++ `originalRealizationTerminal_holds) (N ++ `terminal_of_ownProduct)
  uses (N ++ `originalRealizationTerminal_holds) (N ++ `ownProduct_of_blockCharts)
  uses (N ++ `terminal_of_ownBlockCharts) (N ++ `terminal_of_ownProduct)
  uses (N ++ `terminal_of_ownBlockCharts) (N ++ `ownProduct_of_blockCharts)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "TOP_CHAIN_TERMINAL_EXACT_FROZEN_TYPE_OWNED_STD3_SAFETY_PASS"

#print axioms Poincare4D.TopChainTerminal.originalRealizationTerminal_holds
#print axioms Poincare4D.TopChainTerminal.terminal_of_ownBlockCharts
