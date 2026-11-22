import GPLProblemRefresh
import GPLPreparedTileStability
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let gpl := `Poincare4D.GPL
  let ns := gpl ++ `Global
  let margin := ns ++ `firstChartMargin_holds
  let piece := ns ++ `refresh_firstPiece
  let generic := ns ++ `supportedProblemRefresh_holds
  let actual := ns ++ `nativeProblemRefresh_holds
  let stable := ns ++ `finite_prepared_tiles_c1
  let modules := #[`GPLRefreshStatements, `GPLRefreshPieces, `GPLProblemRefresh, `GPLPreparedTileStability]
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"REFRESH_MODULE {m} OWNED {names.size}"
  let bound (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong source module for {n}"
  for (n, m) in #[
      (ns ++ `Problem, `GPLGlobalStatements),
      (ns ++ `Problem.separated, `GPLGlobalStatements),
      (ns ++ `Problem.prepared, `GPLGlobalStatements),
      (ns ++ `Piece, `GPLGlobalStatements),
      (ns ++ `Window, `GPLGlobalStatements),
      (ns ++ `commonCapture_holds, `GPLCommonCapture),
      (ns ++ `captureEndpoint_holds, `GPLCommonCapture),
      (ns ++ `oneCommonNative_holds, `GPLNativeMoveTransfer),
      (ns ++ `OneCommonMove, `GPLOneCommonStatements),
      (ns ++ `transition_smooth_at, `GPLPaste),
      (ns ++ `invariant_of_fixed_compl, `GPLGlobalLift),
      (ns ++ `smooth_chart_slice, `GPLTransport),
      (ns ++ `extend_near_compact, `GPLUpdate),
      (ns ++ `uniform_c1_local, `GPLUpdate),
      (gpl ++ `c1_sheet_stability, `GPLStable)] do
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
    logInfo m!"REFRESH_USES {root} {required}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (p, t, m) in #[
      (margin, ns ++ `firstChartMarginTarget, `GPLRefreshPieces),
      (generic, ns ++ `supportedProblemRefreshTarget, `GPLProblemRefresh),
      (actual, ns ++ `nativeProblemRefreshTarget, `GPLProblemRefresh)] do
    bound p m
    bound t `GPLRefreshStatements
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
    logInfo m!"REFRESH_EXACT_TYPE {p} {t} AXIOMS {axioms}"

  checkUses margin (#[`Geometry.compatible, `Piece.image_in_chart, `Piece.parameter_cover].map (ns ++ ·))
  checkUses piece (#[`smooth_chart_slice, `extend_near_compact,
    `Piece.coordinates, `Piece.image_in_chart].map (ns ++ ·))
  checkUses generic (#[`refresh_firstPiece, `Window.cover, `Problem.separated,
    `Problem.prepared, `invariant_of_fixed_compl].map (ns ++ ·))
  checkUses actual (#[`firstChartMargin_holds, `OneCommonMove.refresh, `OneCommonMove.same_source,
    `supportedProblemRefresh_holds, `oneCommonNative_holds].map (ns ++ ·))
  checkUses stable #[ns ++ `uniform_c1_local, gpl ++ `c1_sheet_stability,
    ns ++ `SupportedVariation.marking, ns ++ `Piece.coordinates]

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
  logInfo m!"GPL_NATIVE_REFRESH_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
