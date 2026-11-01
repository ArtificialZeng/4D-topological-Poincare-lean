import SphereChartIndexMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereChartIndexGate
theorem checked_raw : Poincare4D.ActualSphereChartLocalIndex.sphereChartLocalIndexTarget := Poincare4D.ActualSphereChartLocalIndex.actual_sphere_chart_local_index
end Poincare4D.ActualSphereChartIndexGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SphereChartLocalTarget,`SphereChartGenerators,`SphereFibreLocalization,`SphereChartGeometry,`SphereCoordinateDegree,`SphereChartNaturality,`SphereChartIndexCore,`SphereChartIndexMain,`AuditSphereChartIndex]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSphereChartIndex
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
  let producers : Array Name := #[`Poincare4D.ActualSphereChartLocalIndex.actual_sphere_chart_local_index]
  let targets : Array Name := #[`Poincare4D.ActualSphereChartLocalIndex.sphereChartLocalIndexTarget]
  let literals : Array Name := #[`Poincare4D.ActualSphereChartLocalIndex.actual_sphere_chart_local_index_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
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
  let defs : Array (Name × Array Name) := #[
    (`Poincare4D.ActualSphereChartLocalIndex.euclideanPointRead,
      #[`DifferentialGeometry.Homology.localTranslationHomologyIso,
        `DifferentialGeometry.Homology.localEuclideanSphereHomologyIso,
        `DifferentialGeometry.LocalDegree.euclideanSphereTopReducedHomologyEquiv]),
    (`Poincare4D.ActualSphereChartLocalIndex.sphereChartRead,
      #[`DifferentialGeometry.Homology.chartLocalHomologyIso,
        `Poincare4D.ActualSphereChartLocalIndex.euclideanPointRead]),
    (`Poincare4D.ActualSphereChartLocalIndex.sphereChartFactor,
      #[`Poincare4D.ActualSphereChartLocalIndex.sphereChartRead,
        `Poincare4D.ActualSphereFiniteLocalDegree.sphereLocalGenerator]),
    (`Poincare4D.ActualSphereChartLocalIndex.coordinateLocalMap,
      #[`DifferentialGeometry.Homology.puncturedNeighborhoodHomologyIso,
        `DifferentialGeometry.Homology.relativeHomologyMap,
        `Poincare4D.ActualSphereChartLocalIndex.coordinateChartMap]),
    (`Poincare4D.ActualSphereChartLocalIndex.coordinateChartMap,
      #[`Poincare4D.ActualSphereChartLocalIndex.physicalChartMap]),
    (`Poincare4D.ActualSphereChartLocalIndex.sphereCoordinateCentered,
      #[`Poincare4D.ActualSphereChartLocalIndex.sphereCoordinateMap])]
  for (n,expected) in defs do
    let some (.defnInfo ci) := env.find? n | throwError "Missing genuine chart definition {n}"
    let used := ci.value.getUsedConstants
    for k in expected do
      unless used.contains k do throwError "Lost actual chart/pair/generator supplier in {n}: {k}"
    for k in used do
      if k.toString.endsWith ".euclideanSphereDegree" || k.toString.endsWith ".actualSphereLocalIndex" ||
          k.toString.endsWith ".orientedEndpointCoefficient" || k.toString.endsWith ".nativeSign" then
        throwError "Assigned desired integer/sign in intrinsic chart definition {n}: {k}"
  liftIO <| IO.println "INTRINSIC_ACTUAL_CHART_GENERATORS_PAIR_MAP_NOT_ASSIGNED_SIGNS"
  let required : Array Name := #[`Poincare4D.ActualSphereChartLocalIndex.sphereChartLocalIndexTarget_holds,`Poincare4D.ActualSphereChartLocalIndex.euclideanPointRead_generator,`Poincare4D.ActualSphereChartLocalIndex.euclideanPointRead_coefficient,`Poincare4D.ActualSphereChartLocalIndex.sphereChartFactor_generator,`Poincare4D.ActualSphereChartLocalIndex.sphereChartFactor_unit,`Poincare4D.ActualSphereChartLocalIndex.fibrePatchHomologyMap,`Poincare4D.ActualSphereChartLocalIndex.fibrePatchHomologyMap_eq_inclusion,`Poincare4D.ActualSphereChartLocalIndex.exists_actual_isolating_chart_open,`Poincare4D.ActualSphereChartLocalIndex.physicalChartMap,`Poincare4D.ActualSphereChartLocalIndex.coordinateChartMap,`Poincare4D.ActualSphereChartLocalIndex.coordinateChartMap_puncture,`Poincare4D.ActualSphereChartLocalIndex.coordinateLocalMap,`Poincare4D.ActualSphereChartLocalIndex.sphereCoordinateMap_continuousOn,`Poincare4D.ActualSphereChartLocalIndex.sphereCoordinateCentered_continuousOn,`Poincare4D.ActualSphereChartLocalIndex.sphereCoordinateCentered_zero_iff,`Poincare4D.ActualSphereChartLocalIndex.sphereCoordinateCentered_isolated,`Poincare4D.ActualSphereChartLocalIndex.coordinateLocalMap_generator,`Poincare4D.ActualSphereChartLocalIndex.sphere_chart_local_square,`Poincare4D.ActualSphereChartLocalIndex.chart_middle_iso_cancel,`Poincare4D.ActualSphereChartLocalIndex.sphere_local_index_eq_chart_degree,`Poincare4D.ActualSphereChartLocalIndex.euclideanPointRead,`Poincare4D.ActualSphereChartLocalIndex.sphereChartRead,`Poincare4D.ActualSphereChartLocalIndex.sphereChartFactor,`Poincare4D.ActualSphereChartLocalIndex.sphereCoordinateMap,`Poincare4D.ActualSphereChartLocalIndex.sphereCoordinateCentered]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["actualSphereLocalIndex_characterization","sphereLocalRead_coefficient","finitePunctureHomologyIso_hom_π","relativeHomologyMap_eq_zero_of_range_subset","puncturedNeighborhoodHomologyIso_hom","chartLocalHomologyIso_inclusion","relativeHomologyMap_comp","euclideanLocalDegree_relativeHomology","euclideanBallLocalGenerator_inclusion","euclideanLocalDegree_eq_sign_det_fderiv"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_COMPLETE_FIBRE_CANONICAL_CHART_UNIT_BOTH_FACTORS_TRUE_COORDINATE_LOCAL_DEGREE_AND_DERIVATIVE_SIGN_NOT_ORIGINAL_NATIVE_OUTWARD_IDENTIFICATION_NORMALIZED_ZERO_OR_WHITNEY_APPLICATION"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
