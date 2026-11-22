import R11FActualBracket
import R11FActualR3
import R11FAnnularProduct
import R11FBandR3
import R11FBoundaryPhase
import R11FCalibration
import R11FCanonicalR3
import R11FClearingLimitR3
import R11FConnectingModel
import R11FFramedCanonicalR3
import R11FFramingModel
import R11FH4FramingLeaf
import R11FReferenceBeltsR3
import R11FReferencePairingR3
import R11FStatementsR3
import R11FTrapChecksR3
import Lean

open Lean Elab Command

private def requireOwner (env : Environment) (name module : Name) : CommandElabM Unit := do
  let some idx := env.getModuleIdxFor? name | throwError "Declaration missing: {name}"
  unless env.header.moduleNames[idx.toNat]! == module do
    throwError "{name} must come from {module}"

private def requireBodyDependency (env : Environment) (name dependency : Name) : CommandElabM Unit := do
  let some decl := env.find? name | throwError "Declaration missing: {name}"
  let some body := decl.value? (allowOpaque := true) | throwError "Body missing: {name}"
  unless body.getUsedConstants.contains dependency do
    throwError "{name} must use {dependency}"

run_cmd do
  let env := (← getEnv).setExporting false
  let owners : Array Name := #[
    `R11FActualBracket, `R11FActualR3, `R11FAnnularProduct, `R11FBandR3, `R11FBoundaryPhase,
    `R11FCalibration, `R11FCanonicalR3, `R11FClearingLimitR3, `R11FConnectingModel,
    `R11FFramedCanonicalR3, `R11FFramingModel, `R11FH4FramingLeaf, `R11FReferenceBeltsR3,
    `R11FReferencePairingR3, `R11FStatementsR3, `R11FTrapChecksR3]
  let known : Array Name := #[`Classical.choice,`Quot.sound,`propext]
  let mut roots : Array Name := #[]
  for owner in owners do
    let some idx := env.header.moduleNames.idxOf? owner | throwError "Module missing: {owner}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "No declarations in {owner}"
    for name in names do
      let some ci := env.find? name | throwError "Owned declaration missing: {name}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Disallowed owned declaration: {name}"
    roots := roots ++ names
    liftIO <| IO.println s!"MODULE {owner} {names.size}"
  for (name, owner) in #[
    (`Poincare4D.R11F.R3.selectedPlusExitBand_of_regular_bracket,`R11FActualBracket),
    (`Poincare4D.R11F.R3.actual_h5TargetAt_of_leaves_R3,`R11FActualR3),
    (`Poincare4D.R11F.RelativePhaseRead.calibratedProduct_of_defect_zero,`R11FAnnularProduct),
    (`Poincare4D.R11F.R3.ClearingBand.exit_transport,`R11FBandR3),
    (`Poincare4D.R11F.RelativePhaseRead.defect_zero_iff_extensions,`R11FBoundaryPhase),
    (`Poincare4D.R11F.relativeAtlas_of_defect_zero,`R11FCalibration),
    (`Poincare4D.R11F.R3.canonical_active_h5_of_relative_products_R3,`R11FCanonicalR3),
    (`Poincare4D.R11F.R3.Reference.endpoint_clearance_without_arrival,`R11FClearingLimitR3),
    (`Poincare4D.R11F.R3.Reference.original_connecting_orbit,`R11FConnectingModel),
    (`Poincare4D.R11F.R3.canonical_active_h5_of_h4_framing_R3,`R11FFramedCanonicalR3),
    (`Poincare4D.R11F.reference_calibrated_framing_nonempty,`R11FFramingModel),
    (`Poincare4D.R11F.H4WhitneyFramingLeaf,`R11FH4FramingLeaf),
    (`Poincare4D.R11F.returned_seam_probe_native,`R11FH4FramingLeaf),
    (`Poincare4D.R11F.canonicalB_fit_of_h4_framing,`R11FH4FramingLeaf),
    (`Poincare4D.R11F.canonicalX_fit_of_h4_framing,`R11FH4FramingLeaf),
    (`Poincare4D.R11F.R3.Reference.original_two_connector_hits,`R11FReferenceBeltsR3),
    (`Poincare4D.R11F.R3.Reference.active_reference_h5OutputR3,`R11FReferencePairingR3),
    (`Poincare4D.R11F.R3.Reference.retained_crossing_at_window_end,`R11FReferencePairingR3),
    (`Poincare4D.R11F.R3.BeltDataR3,`R11FStatementsR3),
    (`Poincare4D.R11F.R3.FinalPairingR3,`R11FStatementsR3),
    (`Poincare4D.R11F.R3.H5OutputR3,`R11FStatementsR3),
    (`Poincare4D.R11F.R3.h5TargetAt_of_leaves_R3,`R11FStatementsR3),
    (`Poincare4D.R11F.R3.no_forward_trapped_plus_R3,`R11FTrapChecksR3),
    (`Poincare4D.R11F.R3.no_backward_trapped_plus_R3,`R11FTrapChecksR3),
    (`Poincare4D.R11F.R3.no_odd_connecting_trapped_plus_R3,`R11FTrapChecksR3)] do
    requireOwner env name owner
  requireBodyDependency env `Poincare4D.R11F.R3.BeltWindowsR3.belts
    `Poincare4D.R11F.R3.ClearingBand.exit_transport
  requireBodyDependency env `Poincare4D.R11F.R3.BeltWindowsR3.belts
    `Poincare4D.R11F.R3.plusSource_clear
  requireBodyDependency env `Poincare4D.R11F.R3.actual_h5TargetAt_of_leaves_R3
    `Poincare4D.R11F.R3.h5TargetAt_of_leaves_R3
  requireBodyDependency env `Poincare4D.R11F.R3.canonical_active_h5_of_relative_products_R3
    `Poincare4D.R11F.R3.canonical_h5_of_relative_products_R3
  requireBodyDependency env `Poincare4D.R11F.R3.canonical_active_h5_of_h4_framing_R3
    `Poincare4D.R11F.R3.canonical_h5_of_relative_products_R3
  requireBodyDependency env `Poincare4D.R11F.RelativePhaseRead.defect_zero_iff_extensions
    `Poincare4D.R11F.relativeGaugeExtension_iff_winding
  requireBodyDependency env `Poincare4D.R11F.relativeAtlas_of_defect_zero
    `Poincare4D.R11F.RelativePhaseRead.defect_zero_iff_extensions
  requireBodyDependency env `Poincare4D.R11F.canonicalB_fit_of_h4_framing
    `Poincare4D.R11F.relativeAtlas_of_defect_zero
  requireBodyDependency env `Poincare4D.R11F.canonicalB_fit_of_h4_framing
    `Poincare4D.R11F.markedProductFitOfAtlas
  requireBodyDependency env `Poincare4D.R11F.canonicalX_fit_of_h4_framing
    `Poincare4D.R11F.relativeAtlas_of_defect_zero
  requireBodyDependency env `Poincare4D.R11F.canonicalX_fit_of_h4_framing
    `Poincare4D.R11F.markedProductFitOfAtlas
  let mut pending := roots.toList
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Closure constant missing: {name}"
      pending := ci.type.getUsedConstants.toList ++ pending
      if let some val := ci.value? (allowOpaque := true) then
        pending := val.getUsedConstants.toList ++ pending
      match ci with
      | .inductInfo v => pending := v.all ++ v.ctors ++ pending
      | .recInfo v =>
        for rule in v.rules do
          pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
      | .axiomInfo _ =>
        unless known.contains name do throwError "Disallowed closure axiom: {name}"
        axioms := axioms.insert name
      | _ => pure ()
  liftIO <| IO.println s!"OWNED {roots.size}; CLOSURE {seen.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "R11F_CONTINUATION4_THROWING_PASS"
