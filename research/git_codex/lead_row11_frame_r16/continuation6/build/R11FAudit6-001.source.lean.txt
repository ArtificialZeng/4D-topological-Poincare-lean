import Lean
import R11FActualSeamScale
import R11FCanonicalExitR3
import R11FCapCrossingModel
import R11FCoreCrossingLabels
import R11FDirectCoreClock
import R11FExitPatchR3
import R11FExitReadR3
import R11FExitTestsR3
import R11FFiniteLevelHit
import R11FPointwiseExitR3
import R11FProtectedCrossings
import R11FReturnIsolation
import R11FSeamCalibration
import R11FShadowBridge
import R11FShadowBridgeModel

open Lean Elab Command

private def requireOwner (env : Environment) (name owner : Name) : CommandElabM Unit := do
  let some idx := env.getModuleIdxFor? name | throwError "Missing declaration {name}"
  unless env.header.moduleNames[idx.toNat]! == owner do
    throwError "{name} must come from {owner}"

private def requireUse (env : Environment) (name dependency : Name) : CommandElabM Unit := do
  let some decl := env.find? name | throwError "Missing declaration {name}"
  let some body := decl.value? (allowOpaque := true) | throwError "Body missing for {name}"
  unless body.getUsedConstants.contains dependency do
    throwError "{name} must use {dependency}"

private def dependencies (ci : ConstantInfo) : List Name :=
  let iface := ci.type.getUsedConstants.toList
  let term := (ci.value? (allowOpaque := true)).toList.flatMap (fun v => v.getUsedConstants.toList)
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
    if n == `Poincare4D.R11F.actualActiveReturns then
      throw "The active upstream witness entered the dependency closure"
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
  for owner in #[`R11FActualSeamScale,`R11FCanonicalExitR3,`R11FCapCrossingModel,
      `R11FCoreCrossingLabels,`R11FDirectCoreClock,`R11FExitPatchR3,`R11FExitReadR3,
      `R11FExitTestsR3,`R11FFiniteLevelHit,`R11FPointwiseExitR3,`R11FProtectedCrossings,
      `R11FReturnIsolation,`R11FSeamCalibration,
      `R11FShadowBridge,`R11FShadowBridgeModel] do
    let some idx := env.header.moduleNames.idxOf? owner | throwError "Missing module {owner}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then
      throwError "Empty module {owner}"
    for name in names do
      let some ci := env.find? name | throwError "Missing owned declaration {name}"
      if name.toString.endsWith "_unsafe_rec" || ci.isUnsafe || ci.isPartial || ci.isAxiom ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Disallowed owned declaration {name}"
    roots := roots ++ names
    liftIO <| IO.println s!"MODULE {owner} {names.size}"
  for (name,owner) in #[
      (`Poincare4D.R11F.R3.canonicalMinusTransport_of_exitPatches,`R11FCanonicalExitR3),
      (`Poincare4D.R11F.R3.pointwiseExit_of_finiteLevelHit,`R11FFiniteLevelHit),
      (`Poincare4D.R11F.canonicalB_separated_end_rooms,`R11FReturnIsolation),
      (`Poincare4D.R11F.R3.gluedExitBelt_level,`R11FExitPatchR3),
      (`Poincare4D.R11F.R3.gluedExit_height_continuous,`R11FExitReadR3),
      (`Poincare4D.R11F.R3.canonicalPlusComparison_of_pointwise,`R11FPointwiseExitR3),
      (`Poincare4D.R11F.R3.canonicalMinusTransport_of_pointwise,`R11FPointwiseExitR3),
      (`Poincare4D.R11F.R3.Reference.model_delta_and_clearance_do_not_give_minus,`R11FExitTestsR3),
      (`Poincare4D.R11F.R3.canonicalMovedPairing_of_capComparison,`R11FProtectedCrossings),
      (`Poincare4D.R11F.R3.Reference.protected_crossing_with_different_carriers,`R11FCapCrossingModel),
      (`Poincare4D.R11F.R3.canonical_plus_unchanged_arc_crossing,`R11FCoreCrossingLabels),
      (`Poincare4D.R11F.R3.canonicalMinusTransport_of_core,`R11FDirectCoreClock),
      (`Poincare4D.R11F.canonicalB_calibratedAtlas_of_shadowLink,`R11FShadowBridge),
      (`Poincare4D.R11F.reference_shadowLink_with_gap,`R11FShadowBridgeModel),
      (`Poincare4D.R11F.full_annular_tube_zero_winding_without_calibrated_atlas,`R11FSeamCalibration),
      (`Poincare4D.R11F.canonicalB_full_read_and_framing_allow_uncalibrated,`R11FActualSeamScale)] do
    requireOwner env name owner
    let some ci := env.find? name | throwError "Missing declaration {name}"
    if ci.type.getUsedConstants.contains `Poincare4D.R11F.actualActiveReturns then
      throwError "An assembly required the upstream active witness {name}"
  requireUse env `Poincare4D.R11F.R3.canonicalPlusComparison_of_pointwise
    `Poincare4D.R11F.R3.canonicalPlusComparison_of_exitPatches
  requireUse env `Poincare4D.R11F.R3.canonicalMinusTransport_of_pointwise
    `Poincare4D.R11F.R3.canonicalMinusTransport_of_exitPatches
  requireUse env `Poincare4D.R11F.R3.canonicalMovedPairing_of_capComparison
    `Poincare4D.R11F.R3.canonicalMovedPairing_of_crossingChecks
  requireUse env `Poincare4D.R11F.MarkedShadowLink.calibrated
    `Poincare4D.R11F.RelativePhaseRead.calibratedOpenPatch_exact
  requireUse env `Poincare4D.R11F.canonicalB_native_seam_required
    `Poincare4D.R11F.native_frame_reads_full_return_collar
  requireUse env `Poincare4D.R11F.canonicalB_rescale_preserves_framing_blocks_atlas
    `Poincare4D.R11F.halfNormalRead_blocks_atlas
  match visit env 8000000 roots.toList with
  | .error msg => throwError "{msg}"
  | .ok (n,axes) => liftIO <| IO.println s!"OWNED {roots.size}; CLOSURE {n}; AXIOMS {axes}"
  liftIO <| IO.println "R11F_CONTINUATION6_THROWING_PASS"
