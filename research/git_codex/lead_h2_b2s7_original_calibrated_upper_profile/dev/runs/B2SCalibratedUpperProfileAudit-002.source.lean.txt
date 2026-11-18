import B2SProfileSectionBounds
import Lean

open Poincare4D.B2S Poincare4D.B2S.UpperProfile

#check exists_originalCalibratedUpperProfile
#check originalProfile_cuts_ordered
#check lowerExtended_coord_on_crossing
#check lowerExtended_pArc_on_crossing
#check qProfileEpsilon_le_gap
#check qProfileEpsilon_lt_anchor
#check qProfileCutoff_lt_anchor
#check qProfileCutoff_lt_radius
#check qProfileRadius_sq_le
#check qProfileSlope_pos
#check qHeightProfile_spec
#check qProfileBand_heights
#check qProfileBand_has_unique_orbit_time
#check qProfile_contains_native_end
#check qHeightCoordinate_at_cut
#check qHeightCoordinate_eq_lowerArc
#check qHeightCoordinate_field
#check qHeightCoordinate_field_le
#check qProfilePotential_field
#check qProfilePotential_direction_le
#check qProfile_band_axis_bounds
#check qProfile_anchor_gt_small
#check qProfile_band_section_bounds
#check qHeightCoordinate_band_field_lt
#check qProfile_band_section_deriv_bounds
#print cut
#print profile
#print qHeightProfile
#print qProfileEpsilon
#print qProfilePotential
#print qProfileDomain
#print qProfileSectionPatch

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let b := `Poincare4D.B2S
  let sc := b ++ `UpperProfile
  let qt := b ++ `UpperTransverse
  let mf := `DifferentialGeometry.Topology.ModelField
  let refs := #[
    (b ++ `NativePair, `B2SData),
    (b ++ `OneCrossing, `B2SStatements),
    (b ++ `crossing_height_strictAnti, `B2SCollarCrossingOrbit),
    (b ++ `upper_crossing_height_strictAnti, `B2SProfileUpperRay),
    (b ++ `OriginalUpperModelTube.extension_field, `B2SOriginalUpperModelSupplier),
    (b ++ `exists_originalUpperModelTube_regular, `B2SOriginalUpperModelRegularValue),
    (b ++ `upperPotential_cut_values, `B2SProfileUpperPotential),
    (b ++ `upperPotential_profile_direction, `B2SProfileUpperPotential),
    (b ++ `upperExtendedModelChart, `B2SOriginalUpperModelGlue),
    (b ++ `OriginalLowerModelTube, `B2SOriginalLowerModelTube),
    (b ++ `OriginalLowerModelTube.anchor_height, `B2SOriginalLowerModelTube),
    (b ++ `lowerArc, `B2SLowerPotentialTarget),
    (b ++ `lowerChart_flow_stays, `B2SOriginalLowerModelOverlap),
    (b ++ `LowerModel.modelLift, `B2SLowerModelLift),
    (b ++ `UpperModel.modelLift, `B2SUpperModelLift),
    (qt ++ `qQuad, `B2SUpperTransverseModel)]
  for (decl, owner) in refs do
    let some idx := env.getModuleIdxFor? decl | throwError "Missing bound declaration {decl}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == owner do throwError "Wrong owner for {decl}: expected {owner}, got {actual}"
  for (name, deps) in #[
      (b ++ `originalProfile_cuts_ordered, #[b ++ `upperOrbit_confined_to_cut, b ++ `lowerChart_flow_stays,
        b ++ `crossing_height_strictAnti]),
      (b ++ `lowerExtended_coord_on_crossing, #[b ++ `lowerChart_flow_scaling,
        b ++ `OriginalLowerModelTube.anchor_ray, b ++ `LowerModel.modelLift]),
      (b ++ `qHeightCoordinate_eq_lowerArc, #[b ++ `upperTube_coord_on_crossing,
        b ++ `lowerExtended_pArc_on_crossing, b ++ `qHeightProfile_calibrates]),
      (b ++ `qHeightProfile_spec, #[sc ++ `profile_deriv_le_neg_slope]),
      (b ++ `qHeightCoordinate_at_cut, #[b ++ `upperPotential_cut_values]),
      (b ++ `qProfilePotential_field, #[b ++ `OriginalUpperModelTube.extension_field,
        qt ++ `fderiv_qQuad_modelField, mf ++ `negPart_modelField]),
      (b ++ `qProfilePotential_direction, #[b ++ `upperPotential_profile_direction]),
      (b ++ `qProfile_band_section_bounds, #[b ++ `upperExtendedModelChart_on_tube, b ++ `qArc_modelLift_bounds,
        b ++ `qProfile_anchor_gt_small]),
      (b ++ `qHeightCoordinate_band_field_lt, #[b ++ `qProfile_band_section_bounds,
        b ++ `qHeightCoordinate_field_le]),
      (b ++ `exists_originalCalibratedUpperProfile, #[b ++ `exists_originalLowerModelTube,
        b ++ `exists_originalUpperModelTube_regular, b ++ `upperCut_in_qProfileSectionPatch,
        b ++ `qHeightCoordinate_eq_lowerArc])] do
    let some ci := env.find? name | throwError "Missing declaration {name}"
    let some value := ci.value? (allowOpaque := true) | throwError "Missing proof {name}"
    let home := env.getModuleIdxFor? name
    let mut pending := value.getUsedConstants
    let mut used : Std.HashSet Name := {}
    while !pending.isEmpty do
      let dep := pending.back!
      pending := pending.pop
      unless used.contains dep do
        used := used.insert dep
        if env.getModuleIdxFor? dep == home then
          if let some localValue := (env.find? dep).bind (·.value? (allowOpaque := true)) then
            pending := pending ++ localValue.getUsedConstants
    for dep in deps do
      unless used.contains dep do throwError "Missing proof dependency {dep} in {name}"
  let mut owned : Array Name := #[]
  for m in #[`B2SUpperProfileScalar, `B2SProfileUpperRay, `B2SProfileUpperPotential,
      `B2SProfileLowerAxis, `B2SOriginalUpperProfile, `B2SProfileCalibration, `B2SProfileSectionBounds] do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing owned module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty owned module {m}"
    owned := owned ++ names
    logInfo m!"CALIBRATED_UPPER_OWNED {m} {names.size}"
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
  logInfo "CALIBRATED_UPPER_EXACT_TYPES_AND_BINDINGS_PASS"
  logInfo m!"CALIBRATED_UPPER_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
