import GPLNativePreparedSard
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let gpl := `Poincare4D.GPL
  let ns := gpl ++ `Global
  let family := ns ++ `fixedSardFamily_holds
  let actual := ns ++ `nativePreparedSard_holds
  let tiles := ns ++ `PreparedTile.native_of_preserves
  let reads := ns ++ `PreparedTile.native_read_domain_on_stable_ball
  let modules := #[`GPLFixedSardStatements, `GPLVectorPasting, `GPLFixedSardFamily,
    `GPLNativeTileTransfer, `GPLNativePreparedSard]
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"FIXED_SARD_MODULE {m} OWNED {names.size}"
  let bound (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong source module for {n}"
  for (n, m) in #[
      (ns ++ `Problem, `GPLGlobalStatements),
      (ns ++ `commonCapture_holds, `GPLCommonCapture),
      (ns ++ `captureEndpoint_holds, `GPLCommonCapture),
      (ns ++ `OneCommonMove.transverseAt, `GPLNativeMoveTransfer),
      (ns ++ `OneCommonMove.refresh, `GPLProblemRefresh),
      (ns ++ `firstChartMargin_holds, `GPLRefreshPieces),
      (ns ++ `finite_prepared_tiles_c1, `GPLPreparedTileStability),
      (ns ++ `SupportedVariation, `GPLPreparedTileStability),
      (ns ++ `transition_smooth_at, `GPLPaste),
      (ns ++ `exists_pasted_family, `GPLPaste),
      (ns ++ `chart_inverse_modulus, `GPLPaste),
      (ns ++ `exists_joint_native_lift, `GPLCarrier),
      (ns ++ `transport_immersion, `GPLTransport),
      (gpl ++ `native_supported_isotopy, `GPLSupported),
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
    logInfo m!"FIXED_SARD_USES {root} {required}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (p, t, m) in #[
      (family, ns ++ `fixedSardFamilyTarget, `GPLFixedSardFamily),
      (actual, ns ++ `nativePreparedSardTarget, `GPLNativePreparedSard)] do
    bound p m
    bound t `GPLFixedSardStatements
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
    logInfo m!"FIXED_SARD_EXACT_TYPE {p} {t} AXIOMS {axioms}"

  checkUses family
    ((#[`exists_pasted_family, `exists_joint_native_lift, `vector_joint_of_chart_marking,
      `vector_smooth_of_chart_marking, `transition_smooth_at].map (ns ++ ·)) ++
      (#[`exists_neighbourhood_cutoff, `native_supported_isotopy].map (gpl ++ ·)))
  checkUses actual ((#[`firstChartMargin_holds, `commonCapture_holds, `captureEndpoint_holds,
    `fixedSardFamily_holds, `finite_prepared_tiles_c1, `FixedSardFamily.vector_eq,
    `OneCommonMove.refresh, `OneCommonMove.transverseAt, `PreparedTile.native_of_preserves,
    `transport_immersion, `chart_inverse_modulus].map (ns ++ ·)) ++
    #[gpl ++ `exists_small_shared_cutoff])
  checkUses tiles #[ns ++ `PreparedTile.preserves,
    `Poincare4D.Thm51Rows34.R2.OrientedCharts.smooth_transition]
  checkUses reads (#[`PreparedTile.native_read_domain, `SupportedVariation.marking,
    `SupportedVariation.smooth_chart, `Piece.coordinates].map (ns ++ ·))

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
  logInfo m!"GPL_FIXED_SARD_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
