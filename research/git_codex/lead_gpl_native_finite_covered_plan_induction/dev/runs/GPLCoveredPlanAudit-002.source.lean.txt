import GPLFiniteCoveredPlan
import Lean

open Lean Elab Command in
run_cmd do
  let ns := `Poincare4D.GPL.Global
  let env := (← getEnv).setExporting false
  let actual := ns ++ `finiteCoveredPlan_holds
  let prefixProof := ns ++ `coveredPlanPrefix_exists
  let advance := ns ++ `CoveredPlanStage.advance
  let tile := ns ++ `PreparedTile.transverse_of_carries
  let modules := #[`GPLCoveredStageStatements, `GPLCoveredStages, `GPLPreparedTileNative,
    `GPLCoveredPlanTrace, `GPLFiniteCoveredPlan]
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"COVERED_PLAN_MODULE {m} OWNED {names.size}"
  let bound (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong source module for {n}"
  for (n, m) in #[
      (ns ++ `Problem, `GPLGlobalStatements),
      (ns ++ `OriginalIncidenceCover, `GPLOriginalIncidenceCover),
      (ns ++ `OriginalIncidenceCores, `GPLCompactTileStatements),
      (ns ++ `originalIncidenceCores_holds, `GPLCompactIncidenceCores),
      (ns ++ `protectedCoreTiles_holds, `GPLProtectedCoreTiles),
      (ns ++ `plannedCoreTiles_holds, `GPLPlannedCoreTiles),
      (ns ++ `OriginalIncidenceCores.tiles_after_plan, `GPLPlannedCoreTiles),
      (ns ++ `OriginalIncidenceCores.covers_current_hit, `GPLCoreTileTransport),
      (ns ++ `PreparedCoreFamily.after_step, `GPLCoreTileTransport),
      (ns ++ `PreparedTile.carries, `GPLCompactTileStatements),
      (ns ++ `plannedSardStep_holds, `GPLPlannedSardStep),
      (ns ++ `CumulativeWindowState.initial, `GPLPlannedSardStep),
      (ns ++ `PlannedSardStep.exact_update, `GPLFixedPlanStepStatements),
      (ns ++ `PlannedSardStep.tiles_same, `GPLFixedPlanStepStatements),
      (ns ++ `native_transverse_of_common_germs, `GPLPlannedTileTransfer),
      (ns ++ `MarkedWindowRefresh.trans, `GPLFixedCapturePlan)] do
    bound n m

  let ownedNames : Std.HashSet Name := owned.foldl (fun acc n => acc.insert n) {}
  let checkUses (root : Name) (required : Array Name) : CommandElabM Unit := do
    let mut reached : Std.HashSet Name := {}
    let mut pending := #[root]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if reached.contains n then continue
      reached := reached.insert n
      if ownedNames.contains n then
        let some ci := env.find? n | throwError "Unknown dependency {n}"
        if let some v := ci.value? (allowOpaque := true) then
          pending := pending ++ v.getUsedConstants
    for n in required do
      unless reached.contains n do throwError "{root} does not use {n}"
    logInfo m!"COVERED_PLAN_USES {root} {required}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let target := ns ++ `finiteCoveredPlanTarget
  bound actual `GPLFiniteCoveredPlan
  bound target `GPLCoveredPlanTrace
  let some ci := env.find? actual | throwError "Missing proof {actual}"
  let some ti := env.find? target | throwError "Missing target {target}"
  let levels := ci.levelParams.map Level.param
  unless levels.length == ti.levelParams.length do throwError "Universe mismatch for {actual}"
  liftTermElabM do
    Meta.forallTelescope ci.type fun args result => do
      unless result == mkAppN (mkConst target levels) args do
        throwError "{actual} does not conclude the exact frozen target {target} on its inputs"
  let axioms ← collectAxioms actual
  unless axioms.all allowed.contains && allowed.all axioms.contains do
    throwError "Unexpected axioms for {actual}: {axioms}"
  logInfo m!"COVERED_PLAN_EXACT_TYPE {actual} {target} AXIOMS {axioms}"

  checkUses actual (#[`protectedCoreTiles_holds, `chooseCoveredPlanBudget, `coveredPlanPrefix_exists,
    `OriginalIncidenceCores.covers_current_hit, `PreparedTile.transverse_of_carries].map (ns ++ ·))
  checkUses prefixProof (#[`CoveredPlanStage.initial, `CumulativeWindowState.initial,
    `plannedSardStep_holds, `OriginalIncidenceCores.tiles_after_plan, `CoveredPlanStage.advance,
    `CoveredPlanTrace.next].map (ns ++ ·))
  checkUses advance (#[`PreparedCoreFamily.after_step, `CoveredPlanStage.protectedIndex,
    `CoveredPlanStage.processedIndex, `PlannedSardStep.cumulative_small,
    `PlannedSardStep.cumulative_inverse_small, `PlannedSardStep.support_union].map (ns ++ ·))
  checkUses tile (#[`Piece.coordinates, `Piece.parameter_cover, `PreparedTile.prepared,
    `native_transverse_of_common_germs].map (ns ++ ·))
  checkUses (ns ++ `CoveredPlanTrace.frames_ambient)
    (#[`CoveredPlanTrace.frames_next, `PlannedSardStep.exact_update].map (ns ++ ·))
  checkUses (ns ++ `CoveredPlanTrace.frames_native)
    (#[`CoveredPlanTrace.frames_next, `PlannedSardStep.exact_update].map (ns ++ ·))

  for n in owned do
    let some ci := env.find? n | throwError "Unknown owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned constant {n}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Unknown constant in closure: {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial constant in closure: {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard axiom in closure: {n}"
      axs := axs.push n
    pending := pending ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      pending := pending ++ v.getUsedConstants
    match ci with
    | .inductInfo v => pending := pending ++ v.ctors.toArray
    | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
    | _ => pure ()
  logInfo m!"GPL_COVERED_PLAN_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axs}"
