import GPLPlannedSardStep
import GPLOriginalIncidenceCover
import Lean

open Lean Elab Command in
run_cmd do
  let gpl := `Poincare4D.GPL
  let ns := gpl ++ `Global
  let env := (← getEnv).setExporting false
  let family := ns ++ `plannedSardFamily_holds
  let step := ns ++ `plannedSardStep_holds
  let tiles := ns ++ `PreparedTile.refresh_after_marked
  let native := ns ++ `native_transverse_of_common_germs
  let cover := ns ++ `originalIncidenceCover_holds
  let modules := #[`GPLFixedPlanStepStatements, `GPLPlannedSardFamily,
    `GPLPlannedTileTransfer, `GPLPlannedSardStep, `GPLOriginalIncidenceCover]
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"PLANNED_STEP_MODULE {m} OWNED {names.size}"
  let bound (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong source module for {n}"
  for (n, m) in #[
      (ns ++ `Problem, `GPLGlobalStatements),
      (ns ++ `FixedChartPlan, `GPLFixedCaptureStatements),
      (ns ++ `MarkedWindowRefresh.trans, `GPLFixedCapturePlan),
      (ns ++ `fixedWindowRefresh_holds, `GPLFixedWindowRefresh),
      (ns ++ `FixedWindowCapture.exists_shared_sard, `GPLFixedCaptureSard),
      (ns ++ `FixedWindowCapture.active_after_lift, `GPLFixedCaptureSard),
      (ns ++ `finite_prepared_tiles_c1, `GPLPreparedTileStability),
      (ns ++ `PreparedTile.native_of_preserves, `GPLNativeTileTransfer),
      (ns ++ `supportedProblemRefresh_holds, `GPLProblemRefresh),
      (ns ++ `vector_joint_of_chart_marking, `GPLVectorPasting),
      (ns ++ `vector_smooth_of_chart_marking, `GPLVectorPasting),
      (ns ++ `transport_immersion, `GPLTransport),
      (ns ++ `exists_pasted_family, `GPLPaste),
      (ns ++ `exists_joint_native_lift, `GPLCarrier),
      (gpl ++ `native_supported_isotopy, `GPLSupported)] do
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
    logInfo m!"PLANNED_STEP_USES {root} {required}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (p, t, m) in #[
      (family, ns ++ `plannedSardFamilyTarget, `GPLPlannedSardFamily),
      (step, ns ++ `plannedSardStepTarget, `GPLPlannedSardStep)] do
    bound p m
    bound t `GPLFixedPlanStepStatements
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
    logInfo m!"PLANNED_STEP_EXACT_TYPE {p} {t} AXIOMS {axioms}"

  checkUses family ((#[`FixedChartPlan.target, `FixedChartPlan.outer_region,
      `exists_pasted_family, `exists_joint_native_lift, `vector_joint_of_chart_marking,
      `vector_smooth_of_chart_marking].map (ns ++ ·)) ++ #[gpl ++ `native_supported_isotopy])
  checkUses step ((#[`fixedWindowRefresh_holds, `plannedSardSeed, `finite_prepared_tiles_c1,
    `FixedWindowCapture.exists_shared_sard, `FixedWindowCapture.active_after_lift,
    `firstChartMargin_holds, `chart_inverse_modulus, `transport_immersion,
    `supportedProblemRefresh_holds, `MarkedWindowRefresh.trans,
    `marked_append_small].map (ns ++ ·)) ++ #[tiles, native])
  checkUses tiles #[ns ++ `refresh_firstPiece, ns ++ `PreparedTile.native_of_preserves,
    `Poincare4D.Thm51Rows34.R2.OrientedCharts.smooth_transition]
  checkUses cover (#[`Problem.prepared, `Problem.separated, `commonCapture_holds,
    `fixedChartPlan_holds, `FixedChartPlan.center_inner].map (ns ++ ·))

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
  logInfo m!"GPL_PLANNED_STEP_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
