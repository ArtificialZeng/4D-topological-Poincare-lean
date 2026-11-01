import OriginalBandFiniteMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereFiniteLocalGate
theorem checked_raw : Poincare4D.ActualSphereFiniteLocalDegree.sphereFiniteLocalDegreeTarget := Poincare4D.ActualSphereFiniteLocalDegree.actual_sphere_finite_local_degree
end Poincare4D.ActualSphereFiniteLocalGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SphereFiniteLocalTarget,`OriginalTubeLocalTarget,`OriginalBandFiniteTarget,`SphereLocalIsomorphism,`SpherePunctureNaturality,`SphereFiniteLocalCore,`SphereFiniteLocalMain,`OriginalTubeLocalCore,`OriginalTubeLocalMain,`OriginalBandFiniteCore,`OriginalBandFiniteMain,`AuditSphereFiniteLocal]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSphereFiniteLocal
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producers : Array Name := #[`Poincare4D.ActualSphereFiniteLocalDegree.actual_sphere_finite_local_degree,`Poincare4D.ActualSphereFiniteLocalDegree.actual_original_tube_finite_local_degree,`Poincare4D.ActualOriginalSphereIdentification.actual_original_band_finite_local_count]
  let targets : Array Name := #[`Poincare4D.ActualSphereFiniteLocalDegree.sphereFiniteLocalDegreeTarget,`Poincare4D.ActualSphereFiniteLocalDegree.originalTubeFiniteLocalDegreeTarget,`Poincare4D.ActualOriginalSphereIdentification.originalSphereFiniteCountTarget]
  let literals : Array Name := #[`Poincare4D.ActualSphereFiniteLocalDegree.actual_sphere_finite_local_degree_literal,`Poincare4D.ActualSphereFiniteLocalDegree.actual_original_tube_finite_local_degree_literal,`Poincare4D.ActualOriginalSphereIdentification.actual_original_band_finite_local_count_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[`Poincare4D.ActualOriginalSphereIdentification.actual_original_band_finite_identification_preserved]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let some preserved := env.find? `Poincare4D.ActualOriginalSphereIdentification.actual_original_band_finite_identification_preserved
    | throwError "Missing entire original identification preservation"
  unless preserved.type == mkConst `Poincare4D.ActualOriginalSphereIdentification.originalSphereIdentificationTarget do
    throwError "Weakened old original-data identification specification"
  let definitions : Array (Name × Array Name) := #[
    (`Poincare4D.ActualSphereFiniteLocalDegree.actualSphereLocalIndex,
      #[`DifferentialGeometry.Homology.finitePunctureHomologyInclusion,
        `Poincare4D.ActualSphereFiniteLocalDegree.fibreRelativeMap,
        `Poincare4D.ActualSphereFiniteLocalDegree.sphereLocalRead,
        `Poincare4D.ActualSphereFiniteLocalDegree.sphereLocalGenerator]),
    (`Poincare4D.ActualSphereFiniteLocalDegree.sphereLocalRead,
      #[`Function.invFun,`Poincare4D.ActualSphereFiniteLocalDegree.spherePunctureMap,
        `DifferentialGeometry.LocalDegree.euclideanSphereTopReducedHomologyEquiv]),
    (`Poincare4D.ActualSphereFiniteLocalDegree.spherePunctureMap,
      #[`DifferentialGeometry.Homology.reducedSingularHomologySuccIso,
        `HomologicalComplex.homologyMap,`DifferentialGeometry.Homology.relativeProjection]),
    (`Poincare4D.ActualSphereFiniteLocalDegree.sphereLocalGenerator,
      #[`Poincare4D.ActualSphereFiniteLocalDegree.spherePunctureMap,
        `DifferentialGeometry.LocalDegree.euclideanSphereTopGenerator])]
  for (n,expected) in definitions do
    let some (.defnInfo ci) := env.find? n | throwError "Missing actual intrinsic definition {n}"
    let used := ci.value.getUsedConstants
    for k in expected do
      unless used.contains k do throwError "Intrinsic definition {n} lost actual supplier {k}"
    for k in used do
      if k.toString.endsWith ".euclideanSphereDegree" || k.toString.endsWith ".tubeIncidenceDegree" ||
          k.toString.endsWith ".nativeSign" || k.toString.endsWith ".meetingCoefficient" then
        throwError "Assigned total/desired sign in independent local definition {n}: {k}"
  liftIO <| IO.println "INTRINSIC_LOCAL_RELATIVE_HOMOLOGY_NOT_ASSIGNED_TOTAL"
  let required : Array Name := #[`Poincare4D.ActualSphereFiniteLocalDegree.sphereFiniteLocalDegreeTarget_holds,`Poincare4D.ActualSphereFiniteLocalDegree.originalTubeFiniteLocalDegreeTarget_holds,`Poincare4D.ActualSphereFiniteLocalDegree.sphere_projection_isIso,`Poincare4D.ActualSphereFiniteLocalDegree.spherePunctureMap_bijective,`Poincare4D.ActualSphereFiniteLocalDegree.sphereLocalRead_map,`Poincare4D.ActualSphereFiniteLocalDegree.sphereLocalRead_coefficient,`Poincare4D.ActualSphereFiniteLocalDegree.sphereLocalRead_zsmul_generator,`Poincare4D.ActualSphereFiniteLocalDegree.spherePunctureMap_naturality,`Poincare4D.ActualSphereFiniteLocalDegree.spherePunctureMap_projection,`Poincare4D.ActualSphereFiniteLocalDegree.spherePunctureMap_finite_decomposition,`Poincare4D.ActualSphereFiniteLocalDegree.fibreRelativeMap_global,`Poincare4D.ActualSphereFiniteLocalDegree.actualSphereLocalIndex_characterization,`Poincare4D.ActualSphereFiniteLocalDegree.sphere_degree_eq_finsum_actual_local,`Poincare4D.ActualSphereFiniteLocalDegree.spherePunctureMap,`Poincare4D.ActualSphereFiniteLocalDegree.sphereLocalGenerator,`Poincare4D.ActualSphereFiniteLocalDegree.sphereLocalRead,`Poincare4D.ActualSphereFiniteLocalDegree.actualSphereLocalIndex,`Poincare4D.ActualSphereFiniteLocalDegree.fibreRelativeMap,`Poincare4D.ActualSphereFiniteLocalDegree.tubeSphereFibreEquiv,`Poincare4D.ActualSphereFiniteLocalDegree.tubeSphereFibreFinite,`Poincare4D.ActualSphereFiniteLocalDegree.actualTubeSourceIndex,`Poincare4D.ActualOriginalSphereIdentification.originalSphereFiniteCountTarget_holds,`Poincare4D.ActualOriginalSphereIdentification.originalSphereFiniteCount_forget]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["finsum_finitePunctureHomologyInclusion_projection","reducedSingularHomologySuccIso_naturality","relativeProjection_chainMap","euclideanSphereDegree_generator","contractibleSpace_poleComplement","isZero_reducedSingularHomology_of_contractible","collapsedSphereMap_fibre","metric_original_slice_range","bandAttachingTube_zero_section","originalSphereIdentificationTarget_holds","normalDiskOnePointSphere"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_FULL_FINITE_FIBRE_LOCAL_RELATIVE_HOMOLOGY_SUM_SAME_ORIGINAL_MORSE_BAND_ALL_OLD_FIELDS_NOT_NATIVE_DERIVATIVE_SIGN_NORMALIZED_ZERO_UNIT_OR_WHITNEY_APPLICATION"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 3 LITERALS 3 STD3 {allowed}"
