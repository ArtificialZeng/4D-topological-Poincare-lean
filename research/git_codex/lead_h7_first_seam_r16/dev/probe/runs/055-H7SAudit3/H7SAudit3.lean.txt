import H7SCarrierLeaves
import H7SLeavesModel
import H7SUpper
import Lean

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[`H7SLeaves, `H7SFrame, `H7SCarrierLeaves, `H7SLeavesModel, `H7SUpper]
  let mut names : Array Name := #[]
  for mod in mods do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing module {mod}"
    names := names ++ env.header.moduleData[idx]!.constNames
  let owned := names
  for name in owned do
    let some ci := env.find? name | throwError "Missing owned declaration {name}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Prohibited flag on {name}"
    if (name.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {name}"

  let closure (roots : Array Name) : CommandElabM (Std.HashSet Name) := do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      if seen.contains name then continue
      seen := seen.insert name
      let some ci := env.find? name | throwError "Unknown kernel dependency {name}"
      if ci.isUnsafe || ci.isPartial || (ci.isAxiom && !allowed.contains name) then
        throwError "Prohibited kernel dependency {name}"
      for d in ci.type.getUsedConstants do
        unless seen.contains d do pending := pending.push d
      if let some value := ci.value? true then
        for d in value.getUsedConstants do
          unless seen.contains d do pending := pending.push d
    return seen

  let checkRoute (proof : Name) (required : Array Name) : CommandElabM Unit := do
    unless owned.contains proof do throwError "Missing owned root {proof}"
    let refs ← closure #[proof]
    for name in required do
      unless refs.contains name do throwError "{proof} does not consume {name}"
  let root := `Poincare4D.H7S.h7Target_of_leaves
  let some ci := env.find? root | throwError "Missing anchored H7 theorem"
  let ty := ci.type.getUsedConstants
  for name in #[`Poincare4D.H7S.H67Leaves, `Poincare4D.H2R5Port.H7TargetR3,
      `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization] do
    unless ty.contains name do throwError "Anchored H7 theorem has the wrong type, missing {name}"
  checkRoute root #[
    `Poincare4D.Section10H6.cancellationProductTarget_holds,
    `Poincare4D.H7S.allSeamsAdapter_holds,
    `Poincare4D.H7S.itineraryOfSeams,
    `Poincare4D.H7S.liveH7_of_orientedItinerary,
    `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget_holds]
  checkRoute `Poincare4D.H7S.h7Target_of_liveLeaves #[
    root, `Poincare4D.H456.H5OutputR4.toPortR4]
  checkRoute `Poincare4D.H7S.Model.threeChunk_blockCharts_of_leaves #[
    `Poincare4D.H7S.Model.h67Leaves_three_chunks,
    `Poincare4D.H7S.itinerary_of_leaves,
    `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget_holds]
  checkRoute `Poincare4D.H7S.poincare_of_anchoredLeaves #[
    root, `Poincare4D.TopChainTerminal.ownProduct_of_blockCharts,
    `Poincare4D.TopChainTerminal.terminal_of_ownProduct]
  checkRoute `Poincare4D.H7S.poincare_of_namedBareProduct #[
    `Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product]
  let seen ← closure owned
  liftIO <| IO.println s!"H7SAudit3 PASS: {owned.size} owned constants, {seen.size} kernel declarations"
