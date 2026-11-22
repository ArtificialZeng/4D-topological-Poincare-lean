import Lean
import R11FAnnularOpenPatch
import R11FAtlasLimits
import R11FDeltaModels
import R11FFixedFrameWinding
import R11FMovedCrossingGerms
import R11FOnCoreTransport
import R11FTransportedProduct
import R11FUniversalFrameR3

open Lean Elab Command

private def requireOwner (env : Environment) (name owner : Name) : CommandElabM Unit := do
  let some idx := env.getModuleIdxFor? name | throwError "Declaration missing: {name}"
  unless env.header.moduleNames[idx.toNat]! == owner do
    throwError "{name} must come from {owner}"

private def requireUse (env : Environment) (name dependency : Name) : CommandElabM Unit := do
  let some decl := env.find? name | throwError "Declaration missing: {name}"
  let some body := decl.value? (allowOpaque := true) | throwError "Body missing: {name}"
  unless body.getUsedConstants.contains dependency do
    throwError "{name} must use {dependency}"

private def dependencies (ci : ConstantInfo) : List Name :=
  let iface := ci.type.getUsedConstants.toList
  let term := (ci.value? (allowOpaque := true)).toList.flatMap
    (fun v => v.getUsedConstants.toList)
  let extra := match ci with
    | .inductInfo v => v.all ++ v.ctors
    | .recInfo v => v.rules.flatMap (fun r => r.ctor :: r.rhs.getUsedConstants.toList)
    | _ => []
  iface ++ term ++ extra

private def visit (env : Environment) (fuel : Nat) (roots : List Name) :
    Except String (Nat × Array Name) := do
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for _ in [:fuel] do
    let n :: more := pending | return (seen.size, axioms.toArray)
    pending := more
    if seen.contains n then
      continue
    let some ci := env.find? n | throw s!"Missing dependency {n}"
    if ci.isAxiom then
      unless #[`Quot.sound, `Classical.choice, `propext].contains n do
        throw s!"Forbidden closure axiom {n}"
      axioms := axioms.insert n
    seen := seen.insert n
    pending := dependencies ci ++ pending
  if pending.isEmpty then
    return (seen.size, axioms.toArray)
  throw "Audit fuel exhausted"

run_cmd do
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  for owner in #[`R11FAnnularOpenPatch,`R11FAtlasLimits,`R11FDeltaModels,`R11FDeltaR3,
      `R11FFixedFrameWinding,`R11FHonestR3,`R11FLocalWindow,`R11FMovedCrossingGerms,`R11FNativeSeam,
      `R11FOnCoreTransport,`R11FTransportedProduct,`R11FUniversalFrameR3] do
    let some idx := env.header.moduleNames.idxOf? owner | throwError "Missing module {owner}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {owner}"
    for name in names do
      let some ci := env.find? name | throwError "Missing owned declaration {name}"
      if name.toString.endsWith "_unsafe_rec" || ci.isUnsafe || ci.isPartial || ci.isAxiom ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Disallowed owned declaration: {name}"
    roots := roots ++ names
    liftIO <| IO.println s!"MODULE {owner} {names.size}"
  for (name,owner) in #[
      (`Poincare4D.R11F.R3.canonical_honest_pairing,`R11FHonestR3),
      (`Poincare4D.R11F.R3.OriginalSegmentBracket.band,`R11FLocalWindow),
      (`Poincare4D.R11F.R3.Reference.model_clearance_delta_no_plus_window,`R11FDeltaModels),
      (`Poincare4D.R11F.R3.Reference.model_windows_delta_without_pairing,`R11FDeltaModels),
      (`Poincare4D.R11F.R3.canonical_complex_delta,`R11FDeltaR3),
      (`Poincare4D.R11F.R3.canonical_plus_source_reaches_on_core,`R11FOnCoreTransport),
      (`Poincare4D.R11F.native_open_patches_cover_full_compact_return,`R11FTransportedProduct),
      (`Poincare4D.R11F.native_frame_covers_initial_shadow,`R11FNativeSeam),
      (`Poincare4D.R11F.return_and_perimeter_without_relative_atlas,`R11FAtlasLimits),
      (`Poincare4D.R11F.RelativePhaseRead.calibratedOpenPatch_exact,`R11FAnnularOpenPatch),
      (`Poincare4D.R11F.same_native_return_two_defects,`R11FFixedFrameWinding),
      (`Poincare4D.R11F.R3.canonicalMovedPairing_of_crossingChecks,`R11FMovedCrossingGerms),
      (`Poincare4D.R11F.R3.canonical_h5_of_h4_framing_R3_universal,`R11FUniversalFrameR3)] do
    requireOwner env name owner
  requireUse env `Poincare4D.R11F.R3.canonicalPairing_of_moved
    `Poincare4D.R11F.R3.canonical_honest_pairing
  requireUse env `Poincare4D.R11F.R3.canonical_h5_of_h4_framing_R3_universal
    `Poincare4D.R11F.R3.canonical_h5_of_leaves_R3
  requireUse env `Poincare4D.R11F.R3.canonicalWindowsOfMoved
    `Poincare4D.R11F.R3.OriginalSegmentBracket.band
  requireUse env `Poincare4D.R11F.R3.canonicalMovedPairing_of_crossingChecks
    `Poincare4D.R11F.R3.transverse_of_sameAscendingNear
  let name := `Poincare4D.R11F.R3.canonical_h5_of_h4_framing_R3_universal
  let some ci := env.find? name | throwError "Universal assembly missing"
  if ci.type.getUsedConstants.contains `Poincare4D.R11F.actualActiveReturns then
    throwError "Universal assembly uses an activity premise"
  match visit env 8000000 roots.toList with
  | .error msg => throwError "{msg}"
  | .ok (n,axes) => liftIO <| IO.println s!"OWNED {roots.size}; CLOSURE {n}; AXIOMS {axes}"
  liftIO <| IO.println "R11F_CONTINUATION5_THROWING_PASS"
