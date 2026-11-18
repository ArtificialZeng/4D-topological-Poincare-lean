import GPLCommonCapture
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.GPL.Global
  let producer := ns ++ `commonCapture_holds
  let consumer := ns ++ `captureEndpoint_holds
  let target := ns ++ `commonCaptureTarget
  let endpoint := ns ++ `captureEndpointTarget
  let modules := #[`GPLCommonCaptureStatements, `GPLCommonCapture]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"CAPTURE_MODULE {m} OWNED {names.size}"
  let bound (n m : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Wrong source module for {n}"
  for n in #[`Problem, `Problem.separated, `Problem.region_regular, `FiniteAtlas.cover,
      `Geometry.compatible, `Window, `Window.cover, `Piece, `Piece.parameter_cover,
      `Piece.image_in_chart, `Piece.coordinates] do
    bound (ns ++ n) `GPLGlobalStatements
  bound (ns ++ `transition_smooth_at) `GPLPaste
  bound (ns ++ `transport_immersion) `GPLTransport
  bound (ns ++ `extend_near_compact) `GPLUpdate
  bound (ns ++ `Geometry.ambient_t2) `GPLCarrier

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
    logInfo m!"CAPTURE_USES {root} {required}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (p, t) in #[(producer, target), (consumer, endpoint)] do
    bound p `GPLCommonCapture
    bound t `GPLCommonCaptureStatements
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
    logInfo m!"CAPTURE_EXACT_TYPE {p} {t} AXIOMS {axioms}"

  checkUses producer (#[`Problem.separated, `Problem.region_regular, `FiniteAtlas.cover,
    `Geometry.compatible, `Window.cover, `Window.captureIndices, `Piece.parameter_cover,
    `Piece.image_in_chart, `Piece.coordinates, `transition_smooth_at, `extend_near_compact,
    `Geometry.ambient_t2].map (ns ++ ·))
  checkUses consumer (#[`Problem.separated, `WindowCapture.covers, `WindowCapture.same_center,
    `WindowCapture.common_slot, `Piece.coordinates].map (ns ++ ·))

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
  logInfo m!"GPL_COMMON_CAPTURE_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
