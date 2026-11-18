import B2SLowerRegularAscent
import Lean

open Poincare4D.B2S Poincare4D.B2S.OriginalLowerLyapunovPiece
open Poincare4D.B2S.OriginalCommonRegularTube

#check exists_originalLowerLyapunovPiece
#check OriginalLowerLyapunovPiece.exists_originalLowerLyapunovCoverage
#check lower_piece_axis_iff
#check lower_endpoint_values
#check lower_piece_quadratic_rate
#check lower_piece_axial_rate
#check lower_piece_index_one_values
#check pure_weights
#check lower_blend_eq
#check central_blend_eq
#check smooth_on_union
#check blend_zero_off_support
#check regular_orbit_piece_in_positiveRoom
#check rate_signs
#check lower_regular_crossing_contracts
#check off_orbit_rates
#check crossing_values
#check lower_combined_derivative
#check lower_combined_nonzero
#check lower_lyapunovOn
#check lower_lyapunovOn_of_field
#check lower_lyapunovOn_state_V
#check lower_rates_under_state_V
#check lower_central_cover
#check central_combined_deriv_on_kernel
#check central_ascent_on_switch
#check lower_oldLevel_ascent
#check central_rate_signs
#check blend_compact_safe
#check frozen_blend_zero_below_lower_cut
#check frozen_blend_zero_germ_at_p
#print OriginalLowerLyapunovPiece
#print LowerLyapunovOn
#print OriginalLowerLyapunovPiece.weightP
#print OriginalLowerLyapunovPiece.weightQ
#print OriginalLowerLyapunovPiece.cutoff
#print lowerClosedOrbitPart
#print OriginalCommonRegularTube.lowerPieceDomain

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let b := `Poincare4D.B2S
  let J := b ++ `OriginalLowerLyapunovPiece
  let B := b ++ `OriginalCommonRegularTube
  let R := b ++ `OriginalCommonCalibratedPatch
  let A := b ++ `OriginalCommonBlendCutoffs
  let bump := (Lean.Name.num `_private.B2SCommonRegularCutoff 0) ++ (b ++ `exists_commonSpatialCutoff)
  let refs := #[
    (b ++ `NativePair, `B2SData),
    (b ++ `OneCrossing, `B2SStatements),
    (b ++ `OriginalCentralLyapunovPatch, `B2SCentralLyapunovTarget),
    (b ++ `OriginalCentralLyapunovPatch.room_eq_swept, `B2SCentralLyapunov),
    (A, `B2SCommonRegularCutoff),
    (bump, `B2SCommonRegularCutoff),
    (A ++ `blend, `B2SCommonRegularBlend),
    (B, `B2SCommonRegularTarget),
    (b ++ `lowerNativeModelBall, `B2SOriginalLowerModelOverlap),
    (b ++ `lowerChart_flow_stays, `B2SOriginalLowerModelOverlap),
    (b ++ `lowerExtendedModelChart, `B2SOriginalLowerModelTube),
    (b ++ `OriginalLowerModelTube.potential_rate, `B2SOriginalLowerModelTube),
    (b ++ `lowerTubeArc_rate, `B2SOriginalLowerAxialRate),
    (b ++ `lowerTube_axial_iff_crossing, `B2SOriginalLowerAxialLocus),
    (b ++ `lowerTube_potential_add_arc_axis, `B2SOriginalLowerAxialDirection),
    (b ++ `lowerChart_index, `B2SLowerPotentialConsumer),
    (b ++ `lowerExtended_coord_on_crossing, `B2SProfileLowerAxis),
    (R ++ `common_oldLevel_ascent, `B2SOriginalCommonHeightAscent)]
  for (decl, owner) in refs do
    let some idx := env.getModuleIdxFor? decl | throwError "Missing bound declaration {decl}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == owner do throwError "Wrong owner for {decl}: expected {owner}, got {actual}"
    logInfo m!"LOWER_LYAPUNOV_IMPORT {decl} {owner}"
  for (name, deps) in #[
      (B ++ `lower_orbit_mem_piece_domain, #[b ++ `crossing_closure_range, b ++ `lowerChart_flow_stays]),
      (B ++ `lower_piece_axis_iff, #[b ++ `lowerExtended_coord_on_crossing, b ++ `lowerTube_axial_iff_crossing]),
      (B ++ `lower_piece_quadratic_rate, #[b ++ `OriginalLowerModelTube.potential_rate]),
      (B ++ `lower_piece_axial_rate, #[b ++ `lowerTubeArc_rate]),
      (B ++ `lower_piece_axial_direction, #[b ++ `lowerTube_potential_add_arc_axis]),
      (b ++ `exists_originalLowerLyapunovPiece, #[bump, b ++ `OriginalCentralLyapunovPatch.closed_sweep,
        B ++ `lower_orbit_mem_piece_domain]),
      (J ++ `central_blend_eq, #[R ++ `weights_exact, A ++ `switch_zero]),
      (J ++ `off_orbit_rates, #[B ++ `lower_piece_axis_iff]),
      (J ++ `lower_lyapunovOn_state_V, #[J ++ `lower_lyapunovOn_of_field]),
      (J ++ `lower_central_cover, #[b ++ `OriginalCentralLyapunovPatch.room_eq_swept, b ++ `crossing_height_strictAnti]),
      (J ++ `central_ascent_on_switch, #[R ++ `common_oldLevel_ascent, J ++ `central_combined_deriv_on_kernel]),
      (J ++ `exists_originalLowerLyapunovCoverage, #[b ++ `exists_originalLowerLyapunovPiece, J ++ `lower_lyapunovOn]),
      (J ++ `lower_oldLevel_ascent, #[J ++ `lower_combined_derivative,
        `DifferentialGeometry.Topology.ModelField.fderiv_nf_modelField])] do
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
    logInfo m!"LOWER_LYAPUNOV_DEPENDENCIES {name} {deps.size}"
  let mut owned : Array Name := #[]
  for m in #[`B2SLowerPieceOrbit, `B2SLowerPieceRates, `B2SLowerPieceCutoff,
      `B2SLowerLyapunovPiece, `B2SLowerLyapunovConsumer, `B2SLowerCentralAscent,
      `B2SLowerRegularAscent] do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing owned module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty owned module {m}"
    owned := owned ++ names
    logInfo m!"LOWER_LYAPUNOV_OWNED {m} {names.size}"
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
  logInfo "LOWER_LYAPUNOV_EXACT_TYPES_AND_BINDINGS_PASS"
  logInfo m!"LOWER_LYAPUNOV_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
