import GPLNativeMoveTransfer
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let gpl := `Poincare4D.GPL
  let global := gpl ++ `Global
  let move := global ++ `oneCommonMove_holds
  let native := global ++ `oneCommonNative_holds
  let sard := gpl ++ `exists_small_shared_cutoff
  let modules := #[`GPLOneCommonStatements, `GPLSharedSard, `GPLOneCommonMove, `GPLNativeMoveTransfer]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"ONE_COMMON_MODULE {m} OWNED {names.size}"
  let bound (n m : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Wrong source module for {n}"
  for (n, m) in #[
      (global ++ `Problem, `GPLGlobalStatements),
      (global ++ `commonCapture_holds, `GPLCommonCapture),
      (global ++ `captureEndpoint_holds, `GPLCommonCapture),
      (gpl ++ `chartHaar, `GPLRegular),
      (gpl ++ `exists_small_regular_on, `GPLDiskRegular),
      (gpl ++ `cutoff_difference_derivative, `GPLDiskRegular),
      (gpl ++ `exists_neighbourhood_cutoff, `GPLSupported),
      (gpl ++ `native_supported_isotopy, `GPLSupported),
      (global ++ `chart_inverse_modulus, `GPLPaste),
      (global ++ `exists_pasted_family, `GPLPaste),
      (global ++ `exists_joint_native_lift, `GPLCarrier),
      (global ++ `transport_immersion, `GPLTransport)] do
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
    logInfo m!"ONE_COMMON_USES {root} {required}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (p, t, m) in #[
      (move, global ++ `oneCommonMoveTarget, `GPLOneCommonMove),
      (native, global ++ `oneCommonNativeTarget, `GPLNativeMoveTransfer)] do
    bound p m
    bound t `GPLOneCommonStatements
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
    logInfo m!"ONE_COMMON_EXACT_TYPE {p} {t} AXIOMS {axioms}"

  checkUses move
    ((#[`commonCapture_holds, `captureEndpoint_holds, `chart_inverse_modulus,
      `exists_pasted_family, `exists_joint_native_lift, `transport_immersion].map (global ++ ·)) ++
     (#[`exists_neighbourhood_cutoff, `native_supported_isotopy,
       `exists_small_shared_cutoff].map (gpl ++ ·)))
  checkUses sard (#[`criticalValuesOn_null, `exists_small_common_regular_on,
    `cutoff_difference_derivative, `sheetTransverse_iff_difference_det].map (gpl ++ ·))
  checkUses native #[move, global ++ `OneCommonMove.transverseAt,
    global ++ `OneCommonMove.active, global ++ `OneCommonMove.same_source,
    `Poincare4D.Thm51Rows34.R2.OrientedCharts.smooth_transition]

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
  logInfo m!"GPL_ONE_COMMON_MOVE_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
