import B2SOriginalEndpointFieldGerm
import B2SOriginalAlignedCancellation
import Lean

open Poincare4D.B2S Poincare4D.B2S.OriginalLowerLyapunovPiece
open Poincare4D.B2S.OriginalStripAlignment

#print NativePair
#print Changes
#print OriginalSweptCalibration
#check changes_of_originalSweptCalibration
#check OriginalLowerLyapunovPiece.lower_lyapunovOn_state_V
#check exists_originalCrossingStripAlignment
#check exists_originalStripAlignment
#check support_admitted
#check smooth_field
#check state_germ
#check strip_germ
#check protected_germ
#check side_germ
#check side_tangent
#check old_height_negative
#check endpoint_model
#check endpoint_model_neighborhood
#check originalModelFieldRatio_smooth
#check originalModelFieldRatio_pos
#check state_eq_pos_smul_strip_at_shared_endpoint_chart
#check lower_lyapunovOn_of_positive_smul
#check lower_lyapunovOn_of_stripAlignment
#check lower_lyapunovOn_of_crossingStripAlignment
#print originalStateChartFootprint
#check originalCalibratedStateSplice
#check original_calibrated_transit_negative
#check original_calibrated_critical_set
#print originalCalibrationCore
#print OriginalAlignedCancellation
#check OriginalAlignedCancellation.protected_collar
#check exists_originalAlignedCancellation
#check original_state_of_chosen_swept_transit
#check changes_of_originalSweptCalibration_spliced

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let b := `Poincare4D.B2S
  let J := b ++ `OriginalLowerLyapunovPiece
  let bump := (Lean.Name.num `_private.B2SCommonRegularCutoff 0) ++ (b ++ `exists_commonSpatialCutoff)
  let refs := #[
    (b ++ `NativePair, `B2SData),
    (b ++ `MorseState, `B2SData),
    (b ++ `Changes, `B2SData),
    (b ++ `OneCrossing, `B2SStatements),
    (bump, `B2SCommonRegularCutoff),
    (b ++ `originalSweep, `B2SSweptClearanceTarget),
    (b ++ `OriginalSweptRoom, `B2SSweptClearanceTarget),
    (b ++ `OriginalSweptCalibration, `B2SSweptClearanceTarget),
    (`Poincare4D.NativeRelativeCancelTransit.calibrated, `NativeRelativeCancelTransit),
    (`Poincare4D.NativeRelativeCancelScalar.inverse_deriv_pos, `NativeRelativeCancelScalar),
    (`Poincare4D.NativeCancelTimeCalculus.Transit.hasDerivAt_g_cancellationFlow, `NativeCancelTimeCalculus),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.contMDiff_field, `NativeCancelFieldAssembly),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelInteriorBadSet.badSet, `NativeCancelInteriorBadSet),
    (b ++ `sweptCalibration_of_badSet_subset, `B2SSweptCalibration),
    (b ++ `changes_of_originalSweptCalibration, `B2SSweptCalibrationConsumer),
    (J ++ `lower_lyapunovOn_state_V, `B2SLowerLyapunovConsumer),
    (J ++ `lower_lyapunovOn_of_field, `B2SLowerLyapunovConsumer),
    (J ++ `lower_combined_nonzero, `B2SLowerLyapunovPiece)]
  for (decl, owner) in refs do
    let some idx := env.getModuleIdxFor? decl | throwError "Missing bound declaration {decl}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == owner do throwError "Wrong owner for {decl}: expected {owner}, got {actual}"
    logInfo m!"STATE_STRIP_ALIGNMENT_IMPORT {decl} {owner}"
  for (name, deps) in #[
      (b ++ `exists_originalFieldSplice, #[bump]),
      (b ++ `exists_originalCrossingStripAlignment, #[b ++ `crossing_closure_compact,
        b ++ `closedOrbit_in_stripAlignmentRoom]),
      (b ++ `OriginalStripAlignment.old_height_negative, #[b ++ `MorseState.negative,
        `DifferentialGeometry.Topology.GradientLikeStrip.neg, b ++ `OriginalFieldSplice.rate_negative]),
      (b ++ `OriginalStripAlignment.endpoint_model, #[`DifferentialGeometry.Topology.GradientLikeStrip.model]),
      (b ++ `OriginalStripAlignment.endpoint_model_neighborhood, #[
        b ++ `OriginalStripAlignment.endpoint_model, b ++ `crossing_closure_range]),
      (b ++ `state_eq_pos_smul_strip_at_shared_endpoint_chart, #[b ++ `MorseState.model,
        `DifferentialGeometry.Topology.GradientLikeStrip.model,
        `DifferentialGeometry.Topology.MorseNormalChart.mfderiv_chart_symm_apply]),
      (J ++ `lower_lyapunovOn_of_positive_smul, #[J ++ `lower_lyapunovOn_of_field,
        J ++ `lower_combined_nonzero, b ++ `original_rate_of_positive_smul]),
      (J ++ `lower_lyapunovOn_of_stripAlignment, #[J ++ `lower_lyapunovOn_of_field]),
      (J ++ `lower_lyapunovOn_of_crossingStripAlignment, #[J ++ `lower_lyapunovOn_of_stripAlignment,
        J ++ `orbit_in_interior, b ++ `lowerClosedOrbitPart_compact]),
      (b ++ `originalCalibratedStateSplice, #[b ++ `MorseState.model,
        b ++ `calibratedSplice_negative,
        `DifferentialGeometry.Topology.MonotoneShift.morseIndex_congr_nhds]),
      (b ++ `original_calibrated_transit_negative, #[
        `Poincare4D.NativeRelativeCancelScalar.inverse_deriv_pos,
        `Poincare4D.NativeCancelTimeCalculus.Transit.hasDerivAt_g_cancellationFlow,
        `Poincare4D.NativeCancelTimeCalculus.Transit.interpolationLineDeriv_g_neg]),
      (b ++ `original_calibrated_critical_set, #[b ++ `OneCrossing.critical_exact,
        `Poincare4D.NativeRelativeCancelTransit.calibrated_not_critical]),
      (b ++ `exists_originalAlignedCancellation, #[b ++ `OriginalSweptCalibration,
        b ++ `originalCalibratedStateSplice, b ++ `originalSweep_open,
        b ++ `original_calibrated_transit_negative, b ++ `original_calibrated_critical_set]),
      (b ++ `original_state_of_chosen_swept_transit, #[b ++ `exists_originalAlignedCancellation,
        b ++ `sweptCalibration_of_badSet_subset]),
      (b ++ `changes_of_originalSweptCalibration_spliced, #[b ++ `exists_originalAlignedCancellation,
        b ++ `OriginalAlignedCancellation.changes, b ++ `Changes])] do
    let some ci := env.find? name | throwError "Missing declaration {name}"
    let some value := ci.value? (allowOpaque := true) | throwError "Missing proof {name}"
    let home := env.getModuleIdxFor? name
    let mut pending := value.getUsedConstants ++ ci.type.getUsedConstants
    let mut used : Std.HashSet Name := {}
    while !pending.isEmpty do
      let dep := pending.back!
      pending := pending.pop
      unless used.contains dep do
        used := used.insert dep
        if env.getModuleIdxFor? dep == home then
          if let some localInfo := env.find? dep then
            pending := pending ++ localInfo.type.getUsedConstants
            if let some localValue := localInfo.value? (allowOpaque := true) then
              pending := pending ++ localValue.getUsedConstants
    for dep in deps do
      unless used.contains dep do throwError "Missing proof dependency {dep} in {name}"
    logInfo m!"STATE_STRIP_ALIGNMENT_DEPENDENCIES {name} {deps.size}"
  let mut owned : Array Name := #[]
  for m in #[`B2SOriginalFieldSplice, `B2SOriginalStripAlignment, `B2SOriginalAlignmentRates,
      `B2SOriginalCalibratedStateSplice, `B2SOriginalTransitDescent, `B2SOriginalAlignedCancellation,
      `B2SOriginalEndpointFieldGerm] do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing owned module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty owned module {m}"
    owned := owned ++ names
    logInfo m!"STATE_STRIP_ALIGNMENT_OWNED {m} {names.size}"
  for name in owned do
    let some ci := env.find? name | throwError "Missing owned declaration {name}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Forbidden owned declaration {name}"
  let allow := #[`propext,`Classical.choice,`Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Missing transitive declaration {name}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial dependency {name}"
      if (`DifferentialGeometry.Topology.TransverseCancellingPair).isPrefixOf name ||
          (`DifferentialGeometry.Topology.IndexZeroCancellingPair).isPrefixOf name then
        throwError "Boundaryless pair dependency {name}"
      if ci.isAxiom then
        unless allow.contains name do throwError "Forbidden transitive axiom {name}"
        axioms := axioms.insert name
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  unless allow.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo "STATE_STRIP_ALIGNMENT_EXACT_TYPES_AND_BINDINGS_PASS"
  logInfo m!"STATE_STRIP_ALIGNMENT_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
