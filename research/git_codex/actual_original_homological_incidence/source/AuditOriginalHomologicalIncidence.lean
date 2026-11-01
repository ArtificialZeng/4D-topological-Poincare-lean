import OriginalBandIncidenceMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalHomologicalIncidenceGate
theorem checked_raw : Poincare4D.ActualOriginalHomologicalIncidence.homologicalIncidenceTarget := Poincare4D.ActualOriginalHomologicalIncidence.actual_homological_incidence
end Poincare4D.ActualOriginalHomologicalIncidenceGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`HomologicalIncidenceTarget,`OriginalBandIncidenceTarget,`SphereIncidenceGeometry,`HomologicalIncidenceCore,`HomologicalIncidenceMain,`OriginalBandIncidenceCore,`OriginalBandIncidenceMain,`AuditOriginalHomologicalIncidence]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalHomologicalIncidence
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalHomologicalIncidence.actual_homological_incidence,`Poincare4D.ActualOriginalHomologicalIncidence.actual_original_band_homological_incidence]
  let targets : Array Name := #[`Poincare4D.ActualOriginalHomologicalIncidence.homologicalIncidenceTarget,`Poincare4D.ActualOriginalHomologicalIncidence.originalBandHomologicalIncidenceTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalHomologicalIncidence.actual_homological_incidence_literal,`Poincare4D.ActualOriginalHomologicalIncidence.actual_original_band_homological_incidence_literal]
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
  let some (.defnInfo ownDegree) := env.find? `Poincare4D.ActualOriginalHomologicalIncidence.tubeIncidenceDegree
    | throwError "Missing intrinsic tube coefficient definition"
  let ownUsed := ownDegree.value.getUsedConstants
  for n in #[`DifferentialGeometry.LocalDegree.euclideanSphereDegree,`Poincare4D.ActualOriginalNormalTubeCollapse.collapsedSphereMap] do
    unless ownUsed.contains n do throwError "Tube coefficient lost actual homological map: {n}"
  let some (.defnInfo sphereDegree) := env.find? `DifferentialGeometry.LocalDegree.euclideanSphereDegree
    | throwError "Missing real library sphere degree"
  let degreeUsed := sphereDegree.value.getUsedConstants
  for n in #[`DifferentialGeometry.Homology.reducedSingularHomologyMap,`DifferentialGeometry.LocalDegree.euclideanSphereTopGenerator,`DifferentialGeometry.LocalDegree.euclideanSphereTopReducedHomologyEquiv] do
    unless degreeUsed.contains n do throwError "Degree is not the genuine reduced H2 action: {n}"
  liftIO <| IO.println "INTRINSIC_ACTUAL_H2_NOT_LABEL_SUM"
  let required : Array Name := #[`Poincare4D.ActualOriginalHomologicalIncidence.homologicalIncidenceTarget_holds,`Poincare4D.ActualOriginalHomologicalIncidence.originalBandHomologicalIncidenceTarget_holds,`Poincare4D.ActualOriginalHomologicalIncidence.tubeIncidenceDegree,`Poincare4D.ActualOriginalHomologicalIncidence.sphere_degree_zero_of_avoids,`Poincare4D.ActualOriginalHomologicalIncidence.sphere_surjective_of_degree_ne_zero,`Poincare4D.ActualOriginalHomologicalIncidence.sphereTargetChange,`Poincare4D.ActualOriginalHomologicalIncidence.sphereTargetChange_degree_unit,`Poincare4D.ActualOriginalHomologicalIncidence.tube_incidence_generator,`Poincare4D.ActualOriginalHomologicalIncidence.tube_incidence_zero_of_disjoint,`Poincare4D.ActualOriginalHomologicalIncidence.tube_incidence_ne_zero_meets,`Poincare4D.ActualOriginalHomologicalIncidence.collapsed_map_target_change,`Poincare4D.ActualOriginalHomologicalIncidence.tube_incidence_target_factor,`Poincare4D.ActualOriginalHomologicalIncidence.tube_incidence_coordinate_independence,`Poincare4D.ActualOriginalHomologicalIncidence.tube_incidence_parallel,`DifferentialGeometry.Homology.reducedSingularHomologyMap,`DifferentialGeometry.LocalDegree.euclideanSphereTopGenerator,`DifferentialGeometry.LocalDegree.euclideanSphereTopReducedHomologyEquiv]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["euclideanSphereDegree_generator","euclideanSphereDegree_eq_of_homotopy","euclideanSphereDegree_isUnit","euclideanSphereDegree_comp","euclideanSphereDegree_const","contractibleSpace_poleComplement","collapsedSphereMap_fibre","parallelCollapseHomotopyTarget_holds","originalBandParallelHomotopyTarget_holds","metric_original_slice_range","bandAttachingTube_zero_section","originalParallelBeltFamily","originalAttachingFamily"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_ORIGINAL_HOMOLOGICAL_INCIDENCE_PARALLEL_INVARIANCE_REAL_HITS_COMMON_TARGET_UNIT_NOT_LOCAL_SIGN_SUM_NORMALIZED_VANISHING_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
