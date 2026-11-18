import B2SOriginalCommonHeightAscent
import Lean

open Poincare4D.B2S Poincare4D.B2S.OriginalCommonCalibratedPatch

#check branch_derivatives
#check native_orbit_kernel
#check common_oldLevel_ascent_of_mixed_injective
#check common_oldLevel_ascent_of_transported_kernel_span
#check common_oldLevel_ascent
#print oldHeightKernel
#print mixedDifferential
#print OldLevelAscent
#print CommonOldLevelAscent
#check DifferentialGeometry.Topology.CrossField.exists_reflection_ascent

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let b := `Poincare4D.B2S
  let room := b ++ `OriginalCommonCalibratedPatch
  let tube := b ++ `OriginalCommonRegularTube
  let ref := `DifferentialGeometry.Topology.CrossField
  let refs := #[
    (b ++ `NativePair, `B2SData),
    (b ++ `OneCrossing, `B2SStatements),
    (tube, `B2SCommonRegularTarget),
    (room, `B2SCommonCalibratedRoom),
    (tube ++ `pBranch, `B2SCommonCalibratedAxis),
    (tube ++ `qBranch, `B2SCommonCalibratedAxis),
    (b ++ `oldHeightKernel, `B2SOriginalMixedTarget),
    (b ++ `mixedDifferential, `B2SOriginalMixedTarget),
    (b ++ `transportedMixedDifferential, `B2SOriginalMixedTarget),
    (tube ++ `mixed_injective_of_transported_kernel_span, `B2SOriginalMixedSpan),
    (tube ++ `actual_mixed_injective_on_heightKernel, `B2SOriginalMixedActualSpan),
    (b ++ `lowerExtended_coord_on_crossing, `B2SProfileLowerAxis),
    (b ++ `upperTube_coord_on_crossing, `B2SProfileUpperPotential),
    (b ++ `qHeightProfile, `B2SOriginalUpperProfile),
    (ref ++ `exists_reflection_ascent, `B2SReferenceTransverseAscent),
    (ref ++ `exists_transverse_bound, `B2SReferenceTransverseAscent)]
  for (decl, owner) in refs do
    let some idx := env.getModuleIdxFor? decl | throwError "Missing bound declaration {decl}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == owner do throwError "Wrong owner for {decl}: expected {owner}, got {actual}"
    logInfo m!"ORIGINAL_ASCENT_IMPORT {decl} {owner}"
  for (name, deps) in #[
      (room ++ `branch_derivatives, #[b ++ `mixedDifferential, tube ++ `pBranch, tube ++ `qBranch]),
      (room ++ `native_orbit_kernel, #[b ++ `lowerExtended_coord_on_crossing,
        b ++ `upperTube_coord_on_crossing, tube ++ `both_read_differentials_injective,
        b ++ `qHeightProfile_spec]),
      (room ++ `common_oldLevel_ascent_of_mixed_injective, #[ref ++ `exists_reflection_ascent,
        ref ++ `exists_transverse_bound, room ++ `native_orbit_kernel, tube ++ `mixed_target_finrank,
        room ++ `ascentCenter_mem, b ++ `mixedDifferential]),
      (room ++ `common_oldLevel_ascent_of_transported_kernel_span, #[tube ++ `mixed_injective_of_transported_kernel_span]),
      (room ++ `common_oldLevel_ascent, #[room ++ `common_oldLevel_ascent_of_mixed_injective,
        tube ++ `actual_mixed_injective_on_heightKernel])] do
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
    logInfo m!"ORIGINAL_ASCENT_DEPENDENCIES {name} {deps.size}"
  let mut owned : Array Name := #[]
  for m in #[`B2SReferenceTransverseAscent, `B2SOriginalAscentRates,
      `B2SOriginalAscentKernel, `B2SOriginalCommonHeightAscent] do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing owned module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty owned module {m}"
    owned := owned ++ names
    logInfo m!"ORIGINAL_ASCENT_OWNED {m} {names.size}"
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
  logInfo "ORIGINAL_ASCENT_EXACT_TYPES_AND_BINDINGS_PASS"
  logInfo m!"ORIGINAL_ASCENT_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
