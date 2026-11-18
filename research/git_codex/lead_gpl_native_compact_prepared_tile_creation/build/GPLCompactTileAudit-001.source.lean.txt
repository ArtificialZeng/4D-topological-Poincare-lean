import GPLCoreTileTransport
import Lean

open Lean Elab Command in
run_cmd do
  let ns := `Poincare4D.GPL.Global
  let env := (← getEnv).setExporting false
  let cores := ns ++ `originalIncidenceCores_holds
  let planned := ns ++ `plannedCoreTiles_holds
  let protection := ns ++ `protectedCoreTiles_holds
  let advance := ns ++ `PreparedCoreFamily.after_step
  let later := ns ++ `PreparedCoreFamily.transverse_after_step
  let modules := #[`GPLCompactTileStatements, `GPLCompactIncidenceCores, `GPLPreparedTileProduct,
    `GPLPlannedCoreTiles, `GPLProtectedCoreTiles, `GPLCoreTileTransport]
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"COMPACT_TILE_MODULE {m} OWNED {names.size}"
  let bound (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong source module for {n}"
  for (n, m) in #[
      (ns ++ `Problem, `GPLGlobalStatements),
      (ns ++ `Window.cover, `GPLGlobalStatements),
      (ns ++ `WindowCapture.covers, `GPLCommonCaptureStatements),
      (ns ++ `OriginalIncidenceCover, `GPLOriginalIncidenceCover),
      (ns ++ `OriginalIncidenceCover.covers_near, `GPLOriginalIncidenceCover),
      (ns ++ `PlannedSardStep.native_inner, `GPLFixedPlanStepStatements),
      (ns ++ `PlannedSardStep.tiles_same, `GPLFixedPlanStepStatements),
      (ns ++ `plannedSardStep_holds, `GPLPlannedSardStep),
      (ns ++ `fixedWindowRefresh_holds, `GPLFixedWindowRefresh),
      (ns ++ `rechart_compact_piece, `GPLFixedWindowRefresh),
      (ns ++ `MarkedWindowRefresh.point, `GPLFixedCapturePlan),
      (ns ++ `PreparedTile, `GPLPreparedTileStability),
      (ns ++ `PreparedTile.native_of_preserves, `GPLNativeTileTransfer)] do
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
    logInfo m!"COMPACT_TILE_USES {root} {required}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (p, t, m) in #[
      (cores, ns ++ `originalIncidenceCoresTarget, `GPLCompactIncidenceCores),
      (planned, ns ++ `plannedCoreTilesTarget, `GPLPlannedCoreTiles),
      (protection, ns ++ `protectedCoreTilesTarget, `GPLProtectedCoreTiles)] do
    bound p m
    bound t `GPLCompactTileStatements
    let some ci := env.find? p | throwError "Missing proof {p}"
    let some ti := env.find? t | throwError "Missing target {t}"
    let levels := ci.levelParams.map Level.param
    unless levels.length == ti.levelParams.length do throwError "Universe mismatch for {p}"
    liftTermElabM do
      Meta.forallTelescope ci.type fun args result => do
        unless result == mkAppN (mkConst t levels) args do
          throwError "{p} does not conclude the exact frozen target {t} on its inputs"
    let axioms ← collectAxioms p
    unless axioms.all allowed.contains && allowed.all axioms.contains do
      throwError "Unexpected axioms for {p}: {axioms}"
    logInfo m!"COMPACT_TILE_EXACT_TYPE {p} {t} AXIOMS {axioms}"

  checkUses cores (#[`OriginalIncidenceCover.covers_near, `compact_cores_subcover,
    `Geometry.compact_balls, `original_open_gap, `Problem.separated].map (ns ++ ·))
  checkUses planned (#[`PlannedSardStep.native_inner, `PlannedSardStep.cumulative_small,
    `fixedWindowRefresh_holds, `WindowCapture.covers, `preparedTileProduct].map (ns ++ ·))
  checkUses protection (#[`OriginalIncidenceCover.prepared, `Window.cover, `rechart_compact_piece,
    `compact_cores_subcover, `preparedTileProduct].map (ns ++ ·))
  checkUses (ns ++ `preparedTileProduct) #[ns ++ `Piece.coordinates,
    ns ++ `Piece.parameter_cover, `Poincare4D.Thm51Rows34.R2.OrientedCharts.smooth_transition]
  checkUses advance (#[`PlannedSardStep.tiles, `PlannedSardStep.tiles_same,
    `RefreshedProblem.same_source, `PreparedCoreFamily.covers].map (ns ++ ·))
  checkUses later (#[`PreparedTile.native_of_preserves, `PlannedSardStep.stability,
    `PreparedCoreFamily.covers, `MarkedWindowRefresh.point].map (ns ++ ·))

  for n in owned do
    let some ci := env.find? n | throwError "Unknown owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned constant {n}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Unknown constant in closure: {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial constant in closure: {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard axiom in closure: {n}"
      axioms := axioms.push n
    pending := pending ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then pending := pending ++ v.getUsedConstants
    match ci with
    | .inductInfo v => pending := pending ++ v.ctors.toArray
    | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
    | _ => pure ()
  logInfo m!"GPL_COMPACT_TILE_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
