import RequestBridge
import RequestTransport
import PlacementRequestDiagram
import Lean

/-! Throwing all-owned safety, standard-axiom, dependency and supplier audit.
Original theorem INCOMPLETE. Geometric producers and framing origin remain open. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`PlacementAliasR2, `PlacementAlias, `PostPassRawTarget,
    `PostPassTowerTarget, `RequestBridgeTarget, `RequestBridge, `RequestTransport,
    `PlacementRequestDiagram]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ns := `Poincare4D.Section10RequestBridge
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty && m != `PlacementAlias then throwError "Empty module {m}"
        owned := owned ++ names
    unless found do throwError "Missing module {m}"
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/axiom/partial/implementedBy {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
  if (env.find? (ns ++ `RawMiddle.XT)).isSome then throwError "Raw phase stores X towers"
  let pass := ns ++ `PassNormalization
  for n in #[ns ++ `PostPassConfiguration, ns ++ `PostPassTowers, ns ++ `RequestFamily] do
    let some ci := env.find? n | throwError "Missing N-indexed type {n}"
    unless ci.type.getUsedConstants.contains pass do throwError "Missing pass index {n}"
    logInfo m!"PASS_INDEX {n}"
  for (a,b) in #[
      (ns ++ `SheetIntersection.equal, ns ++ `PassNormalization.descending),
      (ns ++ `SheetIntersection.equal, ns ++ `ascending),
      (ns ++ `PostPassConfiguration.coefficient_comparison, ns ++ `PassNormalization.basis),
      (ns ++ `WhitneyPair.opposite, ns ++ `PostPassConfiguration.sign),
      (ns ++ `WhitneyAttachment.d_half, ns ++ `PassNormalization.descending),
      (ns ++ `WhitneyAttachment.a_half, ns ++ `ascending),
      (ns ++ `PostPassTowers.coverage, ns ++ `IntersectionEvent),
      (ns ++ `PostPassTowers.coverage, ns ++ `Excess),
      (ns ++ `PostPassTowers.attachment, ns ++ `WhitneyAttachment),
      (ns ++ `PostPassTowers.sourceFrame, `Poincare4D.ThreadingContract.ActualFramedTower),
      (ns ++ `RequestFamily.Xmorse, ns ++ `PostPassTowers.XT),
      (ns ++ `RelativeMorseData.flow, `Poincare4D.ThreadingContract.LocalMorseFlow),
      (ns ++ `RelativeMorseData.source_level, `Poincare4D.ThreadingContract.LocalMorseFlow.height),
      (ns ++ `PlacementInput.geometry, `Poincare4D.PlacementContractR2.SixStageGeometry),
      (ns ++ `PlacementInput.raw, ns ++ `PlacementInput.source),
      (ns ++ `PlacementInput.lift, ns ++ `PlacementInput.source),
      (ns ++ `restrictReturnedHandle, `Poincare4D.ThreadingContract.SameTrackTube)] do
    let some ci := env.find? a | throwError "Missing typed source {a}"
    unless ci.type.getUsedConstants.contains b do throwError "Missing typed binding {a}: {b}"
  for (a,b) in #[
      (ns ++ `Excess, ns ++ `PostPassConfiguration.standard),
      (ns ++ `Excess, ns ++ `PassNormalization.matching),
      (ns ++ `RequestFamily.Xrequest, ns ++ `PostPassTowers.sourceFrame),
      (ns ++ `RequestFamily.Xrequest, ns ++ `PostPassTowers.targetFrame),
      (ns ++ `RequestFamily.Xrequest, ns ++ `RelativeMorseData.flow),
      (ns ++ `RequestFamily.toLegacy, ns ++ `RequestFamily.Xrequest),
      (ns ++ `PlacementInput.placement, `Poincare4D.PlacementContractR2.ControlledSBPlacement.toPlacement),
      (ns ++ `per_request_attaching_model,
        `Poincare4D.PlacementContractR2.ControlledSBPlacement.toPlacement_attaching_model),
      (ns ++ `PlacementInput.chosen, `Poincare4D.ThreadingContract.chosenHandleOfRelative),
      (ns ++ `restrictReturnedHandle, ns ++ `compactRadiusInclusion)] do
    let some ci := env.find? a | throwError "Missing dependency source {a}"
    let used := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | _ => #[]
    unless used.contains b do throwError "Missing actual dependency {a}: {b}"
  for (n,m) in #[
      (`Poincare4D.PlacementContractR2.SourcePlacement, `ControlledSBPlacementTargetR2),
      (`Poincare4D.PlacementContractR2.sourceTheorem51Target, `ControlledSBPlacementTargetR2),
      (`Poincare4D.PlacementContractR2.rawModelComparisonTarget, `ControlledSBPlacementTargetR2),
      (`Poincare4D.PlacementContractR2.collarLiftTarget, `ControlledSBPlacementTargetR2),
      (`Poincare4D.PlacementContractR2.ControlledSBPlacement.toPlacement, `PlacementProjectionR2),
      (`Poincare4D.ThreadingContract.ActualFramedTower, `ThreadingReturnTarget),
      (`Poincare4D.ThreadingContract.ReturnedHandle, `ThreadingReturnTarget),
      (`Poincare4D.Section10SkeletonR3.H4TargetR3, `Section10SkeletonTargetR3)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Rebound supplier {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Supplier nonstandard axioms {n}: {axs}"
    logInfo m!"SUPPLIER {n} MODULE {m}"
  for short in #[`postPassTowerTarget, `requestFamilyTarget, `requestBridgeTarget,
      `h4RequestTarget, `placementInputTarget, `Placement.controlledPlacementTarget] do
    let n := ns ++ short
    unless owned.contains n do throwError "Unenumerated target {n}"
    let some ci := env.find? n | throwError "Missing target {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing target module {n}"
    let m := env.header.moduleNames[idx.toNat]!
    logInfo m!"TARGET {n} MODULE {m}\nTYPE {ci.type}"
  liftIO <| IO.println s!"REQUEST_BRIDGE_ALL_OWNED_COUNT {owned.size}"
  liftIO <| IO.println "REQUEST_BRIDGE_ALL_OWNED_SAFE_STD3_AND_BINDINGS_PASS"
  liftIO <| IO.println "GEOMETRIC_PRODUCERS_OPEN; ORIGINAL_THEOREM_INCOMPLETE"

#print axioms Poincare4D.Section10RequestBridge.requestBridgeTarget_holds
#print axioms Poincare4D.Section10RequestBridge.restrictReturnedHandle
#print axioms Poincare4D.Section10RequestBridge.per_request_attaching_model
