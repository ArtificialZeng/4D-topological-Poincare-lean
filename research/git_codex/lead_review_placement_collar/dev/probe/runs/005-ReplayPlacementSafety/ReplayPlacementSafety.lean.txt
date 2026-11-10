import PlacementProjection
import Lean

/-! Throwing all-owned gate: typing/provenance/safety, never geometric existence. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mods : Array Name := #[`PlacementGeometry, `ControlledSBPlacementTarget, `PlacementProjection]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut owned : Array Name := #[]
  for m in mods do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ names
    unless found do throwError "Missing owned module {m}"
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/axiom/implementedBy owned constant {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
  let ns := `Poincare4D.PlacementContract
  let some (.defnInfo edgeDef) := env.find? (ns ++ `edgeFillRel) |
    throwError "Missing actual edge filling relation"
  unless edgeDef.value.getUsedConstants.contains `Poincare4D.FiniteCorrectedOuterMark.markingTwist do
    throwError "Actual edge filling silently lost the child marking twist"
  let target := ns ++ `controlledSBPlacementTarget
  match env.find? target with
  | some (.defnInfo v) =>
    unless v.type == mkSort Level.zero do throwError "Existence target no longer Prop"
    let used := v.value.getUsedConstants
    unless used.contains (ns ++ `ControlledSBPlacement) && used.contains (ns ++ `SixStageGeometry) do
      throwError "Target lost original input or actual output"
    if used.contains `Poincare4D.Consumers.ModelTowerStandard ||
        used.contains `Poincare4D.ThreadingContract.OpenCassonPlacement then
      throwError "Target has acquired a success-input shortcut"
  | _ => throwError "Existence target must remain an unproved definition"
  if env.contains (ns ++ `controlledSBPlacementTarget_holds) then
    throwError "Unexpected theorem claiming geometric existence"
  for s in #[`BlockSpine, `SpineData, `ZeroFramingCalibration, `SmoothStage,
      `SBDefiningData, `SBRetainedGeometry, `RootCoordinates, `SixStageGeometry,
      `ControlledSBPlacement] do
    match env.find? (ns ++ s) with
    | some (.inductInfo _) => pure ()
    | _ => throwError "Missing Type-level data record {s}"
  for short in #[`SixStageGeometry.mk, `ControlledSBPlacement.mk, `SBDefiningData.mk,
      `SBRetainedGeometry.mk] do
    let some ci := env.find? (ns ++ short) | throwError "Missing constructor {short}"
    let used := ci.type.getUsedConstants
    for forbidden in #[`Poincare4D.ThreadingContract.OpenCassonPlacement,
        `Poincare4D.ThreadingContract.RelativeOpenStandard,
        `Poincare4D.ThreadingContract.ChosenHandle,
        `Poincare4D.Consumers.ModelTowerStandard] do
      if used.contains forbidden then throwError "Conclusion disguised as field: {short}: {forbidden}"
  for (name, supplier) in #[
      (`ControlledSBPlacement.toPlacement, `ControlledSBPlacement.intoTower),
      (`ControlledSBPlacement.toPlacement, `ControlledSBPlacement.collar),
      (`ControlledSBPlacement.toPlacement, `ControlledSBPlacement.embedding),
      (`ControlledSBPlacement.toPlacement, `rootInCollar_embedding),
      (`ControlledSBPlacement.toPlacement_attaching_model, `SBRetainedGeometry.model_root),
      (`ControlledSBPlacement.retained_not_compact, `SBRetainedGeometry.retained_dense),
      (`ControlledSBPlacement.retained_not_compact, `SBRetainedGeometry.endPoint),
      (`ControlledSBPlacement.no_compactHandle_substitute, `ControlledSBPlacement.retained_not_compact)] do
    let n := ns ++ name
    let expected := ns ++ supplier
    let mut pending : Array Name := #[n]
    let mut seen : Array Name := #[]
    let mut found := false
    while !pending.isEmpty && !found do
      let c := pending.back!
      pending := pending.pop
      unless seen.contains c do
        seen := seen.push c
        let body ← match env.find? c with
          | some (.defnInfo v) => pure v.value
          | some (.thmInfo v) => pure v.value
          | _ => throwError "Missing proof/definition {c}"
        for d in body.getUsedConstants do
          if d == expected then found := true
          if owned.contains d && !seen.contains d then
            match env.find? d with
            | some (.defnInfo _) | some (.thmInfo _) => pending := pending.push d
            | _ => pure ()
    unless found do throwError "Expected same-data supplier absent {n}: {expected}"
  for (name, module) in #[
      (`Poincare4D.ThreadingContract.OpenCassonPlacement, `ThreadingChartTarget),
      (`Poincare4D.Consumers.ModelTowerStandard, `TowerConsumer),
      (`Poincare4D.CoreCassonTarget.CandidateCassonSpace, `CandidateTargets),
      (`Poincare4D.CoreCassonTarget.NoTerminalVertices, `CandidateTargets)] do
    let some idx := env.getModuleIdxFor? name | throwError "Missing upstream {name}"
    unless env.header.moduleNames[idx.toNat]! == module do throwError "Rebound upstream {name}"
  liftIO <| IO.println s!"PLACEMENT_ALL_OWNED_COUNT {owned.size}"
  liftIO <| IO.println "PLACEMENT_CONTRACT_SAFE_STD3_PASS"
  liftIO <| IO.println "SUPPLIED_GEOMETRY_PROJECTION_ONLY; THEOREM_5_1_UNPROVED; ORIGINAL_THEOREM_INCOMPLETE"

#print axioms Poincare4D.PlacementContract.ControlledSBPlacement.toPlacement
#print axioms Poincare4D.PlacementContract.ControlledSBPlacement.retained_not_compact
#print axioms Poincare4D.PlacementContract.ControlledSBPlacement.no_compactHandle_substitute
