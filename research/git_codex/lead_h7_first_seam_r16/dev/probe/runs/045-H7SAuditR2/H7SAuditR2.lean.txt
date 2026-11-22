import H7SReviewCheck
import H7SModelItinerary
import Lean

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[`H7SReviewCheck, `H7SOrient, `H7SStatementsR2, `H7SAllSeams,
    `H7SItineraryR2, `H7SModelTransport, `H7SModelBands, `H7SModelChain, `H7SModelExchange,
    `H7SModelItinerary]
  let mut owned : Array Name := #[]
  for mod in mods do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing R2 module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  for name in owned do
    let some ci := env.find? name | throwError "Missing owned declaration {name}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Prohibited flag on {name}"
    if (name.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {name}"
  let dependencies (ci : ConstantInfo) :=
    let ty := ci.type.getUsedConstants
    match ci with
    | .thmInfo v => ty ++ v.value.getUsedConstants
    | .defnInfo v => ty ++ v.value.getUsedConstants
    | .opaqueInfo v => ty ++ v.value.getUsedConstants
    | _ => ty
  let root := `Poincare4D.H7S.allSeamsAdapter_holds
  let target := `Poincare4D.H7S.AllSeamsAdapterTarget
  let some proof := env.find? root | throwError "Missing frozen adapter proof"
  unless proof.type == mkConst target (proof.levelParams.map Level.param) do
    throwError "All-seams adapter has the wrong frozen type"
  let some idx := env.getModuleIdxFor? target | throwError "Missing frozen adapter statement"
  unless env.header.moduleNames[idx.toNat]! == `H7SStatementsR2 do
    throwError "All-seams statement came from a different module"
  let consumes (p q : Name) : CommandElabM Unit := do
    unless owned.contains p do throwError "Consumer is outside R2: {p}"
    let module := env.getModuleIdxFor? p
    let mut pending := #[p]
    let mut visited : Std.HashSet Name := {}
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      if visited.contains name then continue
      visited := visited.insert name
      let some ci := env.find? name | throwError "Missing consumer declaration {name}"
      let hasProjection := (env.getProjectionFnInfo? q).any fun info =>
        (ci.value? true).any fun value => (value.find? fun e =>
          match e with
          | .proj structName i _ => structName == info.ctorName.getPrefix && i == info.i
          | _ => false).isSome
      let refs := dependencies ci
      if refs.contains q || hasProjection then return
      for d in refs do
        if env.getModuleIdxFor? d == module then pending := pending.push d
    throwError "{p} and its local proof declarations do not reference {q}"
  consumes root `Poincare4D.H7S.oriented_faceIncidence_all
  consumes root `Poincare4D.H7S.pasteOddLower
  consumes root `Poincare4D.H7S.pastedOffSideContinuation
  consumes `Poincare4D.H7S.itineraryOfSeams `Poincare4D.H7S.AllSeamReads.continuation
  consumes `Poincare4D.H7S.Model.modelItinerary root
  consumes `Poincare4D.H7S.Model.modelItinerary `Poincare4D.H7S.itineraryOfSeams
  consumes `Poincare4D.H7S.h7_of_orientedItinerary `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget_holds
  consumes `Poincare4D.H7S.liveH7_of_orientedItinerary `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget_holds

  let mut todo := owned
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | throwError "Unknown dependency {name}"
    if ci.isUnsafe || ci.isPartial || (ci.isAxiom && !allowed.contains name) then
      throwError "Prohibited kernel dependency {name}"
    for d in dependencies ci do
      unless seen.contains d do todo := todo.push d
  liftIO <| IO.println s!"H7SAuditR2 PASS: {owned.size} owned constants, {seen.size} kernel declarations"
