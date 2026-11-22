import B2SCommonCalibratedComparison
import Lean

open Poincare4D.B2S Poincare4D.B2S.OriginalCommonCalibratedPatch

#check exists_originalCommonCalibratedPatch
#check exists_originalCommonCalibratedBand
#check open_room
#check room_eq_swept
#check shorter_center_in_room
#check section_coordinates
#check p_positive
#check q_above_cutoff
#check lower_axis_iff_crossing
#check p_zero_iff
#check q_zero_iff
#check coincidence_on_crossing
#check weights_exact
#check weights_pos_iff
#check pAxial_rate
#check qCalibrated_rate
#check weighted_axial_contractions
#check pQuadratic_rate
#check qQuadratic_rate
#check quadratic_rates_zero_iff
#check weighted_quadratic_rates
#check weighted_quadratic_sum_pos_iff
#check quadratic_blend_rate
#check quadratic_blend_zero_on_crossing
#check axial_blend_rate_on_crossing
#check axial_blend_neg_on_crossing
#check OriginalCommonRegularTube.transition_reads
#check OriginalCommonRegularTube.transition_preserves_height
#check pAxial_sq
#check qCalibrated_sq
#check branch_value_rate_bounds
#check branch_one_values
#check branch_one_compare_iff
#check branch_one_axial_error_bounds
#print commonCalibratedGood
#print calibratedSubTube
#print OriginalCommonCalibratedPatch
#print OriginalCommonRegularTube.pAxial
#print OriginalCommonRegularTube.qAxial
#print OriginalCommonRegularTube.qCalibrated
#print OriginalCommonRegularTube.pQuadratic
#print OriginalCommonRegularTube.qQuadratic
#print OriginalCommonRegularTube.pBranch
#print OriginalCommonRegularTube.qBranch
#print OriginalCommonRegularTube.pqTransition

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let b := `Poincare4D.B2S
  let room := b ++ `OriginalCommonCalibratedPatch
  let tube := b ++ `OriginalCommonRegularTube
  let a := b ++ `OriginalCommonBlendCutoffs
  let refs := #[
    (b ++ `NativePair, `B2SData),
    (b ++ `OneCrossing, `B2SStatements),
    (tube, `B2SCommonRegularTarget),
    (b ++ `commonRegularMove, `B2SCommonRegularTarget),
    (tube ++ `project_move, `B2SCommonRegularTarget),
    (tube ++ `projection_smooth, `B2SCommonRegularRead),
    (tube ++ `both_reads_field, `B2SCommonRegularField),
    (a, `B2SCommonRegularCutoff),
    (a ++ `weightP, `B2SCommonRegularCutoff),
    (a ++ `weightQ, `B2SCommonRegularCutoff),
    (a ++ `blend_rate, `B2SCommonRegularBlend),
    (b ++ `exists_originalCommonRegularBand, `B2SCommonRegularBlend),
    (b ++ `qProfileSectionPatch, `B2SProfileSectionBounds),
    (b ++ `upperCut_in_qProfileSectionPatch, `B2SProfileSectionBounds),
    (b ++ `qHeightCoordinate_eq_lowerArc, `B2SProfileCalibration),
    (b ++ `qProfile_tube_axis, `B2SProfileCalibration),
    (b ++ `qHeightCoordinate_field, `B2SOriginalUpperProfile),
    (b ++ `lowerExtended_pArc_on_crossing, `B2SProfileLowerAxis),
    (b ++ `lowerArc_model_deriv, `B2SLowerPotential),
    (b ++ `lowerQuad_rate_pos, `B2SLowerPotential),
    (b ++ `upperTube_axial_iff_crossing, `B2SProfileUpperPotential),
    (b ++ `upperTube_potential_field_zero_iff_crossing, `B2SProfileUpperPotential),
    (b ++ `upperNativeChart, `B2SOriginalUpperModelLift),
    (b ++ `lowerChart, `B2SLowerPotentialTarget)]
  for (decl, owner) in refs do
    let some idx := env.getModuleIdxFor? decl | throwError "Missing bound declaration {decl}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == owner do throwError "Wrong owner for {decl}: expected {owner}, got {actual}"
    logInfo m!"COMMON_CALIBRATED_IMPORT {decl} {owner}"
  for (name, deps) in #[
      (b ++ `exists_originalCommonCalibratedPatch, #[`generalized_tube_lemma,
        tube ++ `inverse_p, tube ++ `project_move, b ++ `upperCut_in_qProfileSectionPatch,
        b ++ `qProfile_tube_axis]),
      (b ++ `exists_originalCommonCalibratedBand, #[b ++ `exists_originalCommonRegularBand,
        b ++ `exists_originalCommonCalibratedPatch]),
      (room ++ `section_coordinates, #[b ++ `qProfileSectionPatch]),
      (b ++ `lower_axis_iff_crossing, #[b ++ `lowerModelTubeChart,
        b ++ `OriginalLowerModelTube.anchor_height, b ++ `OriginalLowerModelTube.anchor_ray]),
      (room ++ `coincidence_on_crossing, #[b ++ `qHeightCoordinate_eq_lowerArc]),
      (room ++ `pAxial_rate, #[tube ++ `both_reads_field, b ++ `lowerArc_model_deriv]),
      (room ++ `qCalibrated_rate, #[b ++ `qHeightCoordinate_field]),
      (room ++ `quadratic_rates_zero_iff, #[b ++ `lowerQuad_rate_pos,
        b ++ `upperTube_potential_field_zero_iff_crossing]),
      (room ++ `weighted_quadratic_sum_pos_iff, #[a ++ `weightP, a ++ `weightQ]),
      (room ++ `quadratic_blend_rate, #[a ++ `blend_rate]),
      (room ++ `axial_blend_rate_on_crossing, #[a ++ `blend_rate, room ++ `coincidence_on_crossing]),
      (tube ++ `transition_reads, #[tube ++ `pqTransition,
        b ++ `lowerExtendedModelChart_on_tube, b ++ `upperExtendedModelChart_on_tube]),
      (room ++ `branch_value_rate_bounds, #[room ++ `pQuadratic_rate, room ++ `qQuadratic_rate]),
      (room ++ `branch_one_compare_iff, #[room ++ `pAxial_sq, room ++ `qCalibrated_sq]),
      (room ++ `branch_one_axial_error_bounds, #[room ++ `branch_one_values,
        room ++ `p_positive, room ++ `qCalibrated_sqrt])] do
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
    logInfo m!"COMMON_CALIBRATED_DEPENDENCIES {name} {deps.size}"
  let mut owned : Array Name := #[]
  for m in #[`B2SCommonCalibratedRoom, `B2SCommonCalibratedAxis,
      `B2SCommonCalibratedRates, `B2SCommonCalibratedComparison] do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing owned module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty owned module {m}"
    owned := owned ++ names
    logInfo m!"COMMON_CALIBRATED_OWNED {m} {names.size}"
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
  for m in #[`B2SOriginalUpperRay, `B2SOriginalUpperPotential,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldLift,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldBand] do
    if env.header.moduleNames.contains m then throwError "Unexpected old module {m}"
  logInfo "COMMON_CALIBRATED_EXACT_TYPES_AND_BINDINGS_PASS"
  logInfo m!"COMMON_CALIBRATED_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
