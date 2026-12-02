import GPLFixedCaptureSard
import GPLPreparedTileRefresh
import Lean

open Lean Elab Command in
run_cmd do
  let gpl := `Poincare4D.GPL
  let ns := gpl ++ `Global
  let env := (← getEnv).setExporting false
  let plan := ns ++ `fixedChartPlan_holds
  let refresh := ns ++ `fixedWindowRefresh_holds
  let select := ns ++ `FixedWindowCapture.exists_shared_sard
  let active := ns ++ `FixedWindowCapture.active_after_lift
  let tile := ns ++ `PreparedTile.refresh_one_common
  let modules := #[`GPLFixedCaptureStatements, `GPLFixedCapturePlan, `GPLFixedWindowRefresh,
    `GPLFixedCaptureSard, `GPLPreparedTileRefresh]
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"FIXED_CAPTURE_MODULE {m} OWNED {names.size}"
  let bound (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong source module for {n}"
  for (n, m) in #[
      (ns ++ `Problem, `GPLGlobalStatements),
      (ns ++ `Problem.separated, `GPLGlobalStatements),
      (ns ++ `Geometry.compatible, `GPLGlobalStatements),
      (ns ++ `WindowCapture.covers, `GPLCommonCaptureStatements),
      (ns ++ `WindowCapture.restricted, `GPLCommonCaptureStatements),
      (ns ++ `RefreshedProblem, `GPLRefreshStatements),
      (ns ++ `refresh_firstPiece, `GPLRefreshPieces),
      (ns ++ `PreparedTile.native_of_preserves, `GPLNativeTileTransfer),
      (ns ++ `nativePreparedSard_holds, `GPLNativePreparedSard),
      (ns ++ `transition_smooth_at, `GPLPaste),
      (ns ++ `extend_near_compact, `GPLUpdate),
      (gpl ++ `exists_small_shared_cutoff, `GPLSharedSard)] do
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
    logInfo m!"FIXED_CAPTURE_USES {root} {required}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (p, t, m) in #[
      (plan, ns ++ `fixedChartPlanTarget, `GPLFixedCapturePlan),
      (refresh, ns ++ `fixedWindowRefreshTarget, `GPLFixedWindowRefresh)] do
    bound p m
    bound t `GPLFixedCaptureStatements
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
    logInfo m!"FIXED_CAPTURE_EXACT_TYPE {p} {t} AXIOMS {axioms}"

  checkUses plan (#[`Geometry.compatible, `Geometry.compact_balls, `CommonCapture.ball_chart].map (ns ++ ·))
  checkUses refresh (#[`MarkedWindowRefresh.point, `WindowCapture.covers, `WindowCapture.restricted,
    `SameWindowGeometry.first_pieces, `Problem.separated, `rechart_compact_piece,
    `transition_smooth_at, `extend_near_compact].map (ns ++ ·))
  checkUses select #[gpl ++ `exists_small_shared_cutoff]
  checkUses active (#[`FixedChartPlan.near_middle, `FixedWindowCapture.covers_near,
    `FixedWindowCapture.near_pair, `Piece.coordinates, `PastedFamily.marking].map (ns ++ ·))
  checkUses tile #[ns ++ `refresh_firstPiece, ns ++ `PreparedTile.native_of_preserves,
    ns ++ `OneCommonMove.same_source, `Poincare4D.Thm51Rows34.R2.OrientedCharts.smooth_transition]
  checkUses (ns ++ `fixedWindowRefresh_afterOneCommonMove)
    #[refresh, ns ++ `MarkedWindowRefresh.ofRefreshed, ns ++ `OneCommonMove.small]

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
    if let some v := ci.value? (allowOpaque := true) then
      pending := pending ++ v.getUsedConstants
    match ci with
    | .inductInfo v => pending := pending ++ v.ctors.toArray
    | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
    | _ => pure ()
  logInfo m!"GPL_FIXED_CAPTURE_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
