import B2SOriginalUpperPotential
import Lean

open Poincare4D.B2S Poincare4D.B2S.UpperTransverse

#check exists_originalUpperModelTube_regular
#check crossing_height_strictAnti
#check upperOrbit_confined_to_cut
#check upperOrbit_posPart_zero
#check upperOrbit_negPart_ne_zero
#check upperOrbit_normalized_direction
#check upperOrbitCoord_radial
#check upperSectionDirection_norm
#check upperSection_anchor
#check upperSection_extended_anchor
#check upperTransversePotential_smooth
#check fderiv_qQuad_apply
#check fderiv_qQuad_modelField
#check fderiv_qQuad_modelField_eq_zero_iff
#check upperTransversePotential_field
#check upperTransversePotential_field_zero_iff
#check upperPotential_cut_values
#check upperTube_projection_eq_cut_iff
#check upperTube_axial_iff_crossing
#check upperTube_potential_field_zero_iff_crossing
#check upperPotential_profile_direction
#check upperPotential_index_two
#print upperSectionDirection
#print upperTransversePotential
#print qArc
#print qPerp
#print qQuad

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let mon := ns ++ `UpperTransverse
  let relative := `Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow
  let model := `DifferentialGeometry.Topology.ModelField
  let refs := #[
    (ns ++ `NativePair, `B2SData),
    (ns ++ `OneCrossing, `B2SStatements),
    (ns ++ `OneCrossing.upper_limit, `B2SStatements),
    (ns ++ `OriginalUpperModelTube, `B2SOriginalUpperModelSupplier),
    (ns ++ `OriginalUpperModelTube.extension_field, `B2SOriginalUpperModelSupplier),
    (ns ++ `upperNativeChart, `B2SOriginalUpperModelLift),
    (ns ++ `upperExtendedModelChart, `B2SOriginalUpperModelGlue),
    (ns ++ `UpperModel.modelLift, `B2SUpperModelLift),
    (relative ++ `π, `NativeRegularFlowDomain),
    (relative ++ `f_π, `NativeRegularFlowDomain),
    (relative ++ `hasDerivAt_symm_flow, `NativeModelFlowConfinement),
    (relative ++ `exists_exit_desc, `NativeModelFlowExits),
    (model ++ `normSq_posPart_antitoneOn, `DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField)]
  for (name, owner) in refs do
    let some idx := env.getModuleIdxFor? name | throwError "Missing bound declaration {name}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == owner do throwError "Wrong owner for {name}: expected {owner}, got {actual}"
  for (name, deps) in #[
      (ns ++ `upperOrbit_confined_to_cut, #[ns ++ `OneCrossing.upper_limit, relative ++ `exists_exit_desc,
        relative ++ `hasDerivAt_symm_flow, model ++ `normSq_posPart_antitoneOn]),
      (ns ++ `upperOrbit_normalized_direction, #[ns ++ `upperOrbit_confined_to_cut,
        relative ++ `hasDerivAt_symm_flow, model ++ `hasDerivAt_negPart_curve]),
      (ns ++ `upperSection_extended_anchor, #[ns ++ `upperSection_anchor, ns ++ `upperCut_mem_core]),
      (mon ++ `fderiv_qQuad_modelField, #[mon ++ `fderiv_qQuad_apply, model ++ `negPart_modelField,
        model ++ `posPart_modelField]),
      (ns ++ `upperTransversePotential_field, #[ns ++ `OriginalUpperModelTube.extension_field,
        mon ++ `fderiv_qQuad_modelField]),
      (ns ++ `upperTube_axial_iff_crossing, #[ns ++ `upperTube_projection_eq_cut_iff,
        ns ++ `upperModelTubeChart, ns ++ `upperSection_anchor, mon ++ `modelLift_on_ray]),
      (ns ++ `upperPotential_profile_direction, #[mon ++ `fderiv_qQuad_add_profile_axis]),
      (ns ++ `upperPotential_index_two, #[ns ++ `OriginalUpperModelTube.index,
        mon ++ `exists_qPerp_ne_zero_of_two_le])] do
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
  for m in #[`B2SUpperTransverseModel, `B2SOriginalUpperRay, `B2SOriginalUpperPotential] do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing owned module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty owned module {m}"
    owned := owned ++ names
    logInfo m!"UPPER_TRANSVERSE_OWNED {m} {names.size}"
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
  for ref in #[`DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldLift,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldBand] do
    if env.header.moduleNames.contains ref then throwError "Reference crossing module was loaded: {ref}"
  logInfo "UPPER_TRANSVERSE_EXACT_TYPES_AND_BINDINGS_PASS"
  logInfo m!"UPPER_TRANSVERSE_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
