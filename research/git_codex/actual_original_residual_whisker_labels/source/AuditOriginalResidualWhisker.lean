import OriginalResidualWhiskerMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualWhiskerLabels

theorem checked_central_phase_raw : originalCentralResidualPhaseNullityTarget :=
  actual_original_central_residual_phase_nullity

end Poincare4D.ActualOriginalResidualWhiskerLabels

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[
    `OriginalResidualWhiskerTarget,`OriginalResidualWhiskerLiteral,
    `OriginalResidualWhiskerCore,`OriginalResidualWhiskerMain,
    `ResidualMarkedPhaseTarget,`ResidualMarkedPhaseLiteral,`ResidualMarkedPhase,
    `ResidualMeridianLatitudeTarget,`ResidualMeridianLatitudeLiteral,`ResidualMeridianLatitude,
    `ResidualMeridianRadiusTarget,`ResidualMeridianRadiusLiteral,`ResidualMeridianRadius,
    `ResidualMeridianPhaseTarget,`ResidualMeridianPhaseLiteral,`ResidualMeridianPhase,
    `ResidualDeepCapLegsTarget,`ResidualDeepCapLegsLiteral,`ResidualDeepCapLegs,
    `AuditOriginalResidualWhisker]
  let ownedSet := owned.foldl (fun (seen : Std.HashSet Name) m => seen.insert m) {}
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalResidualWhisker
    if ownedSet.contains m then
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

  let producers : Array Name := #[
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_original_central_residual_phase_nullity,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_marked_phase,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_meridian_latitude,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_meridian_radius,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_meridian_phase,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_deep_cap_legs]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalResidualWhiskerLabels.originalCentralResidualPhaseNullityTarget,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.residualMarkedPhaseTarget,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.residualMeridianLatitudeTarget,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.residualMeridianRadiusTarget,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.residualMeridianPhaseTarget,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.residualDeepCapLegsTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_original_central_residual_phase_nullity_literal,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_marked_phase_literal,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_meridian_latitude_literal,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_meridian_radius_literal,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_meridian_phase_literal,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_deep_cap_legs_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual phase producer {producers[i]!}"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact raw type {targets[i]!}"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw {targets[i]!}"
    let some li := env.find? literals[i]! | throwError "Missing complete literal {literals[i]!}"
    unless li.type.isForall do throwError "Expected inline complete literal {literals[i]!}"
    unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do
      throwError "Changed complete raw literal {literals[i]!}"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"

  let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,
    `List.attachWith,`Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if let some imp := Lean.Compiler.getImplementedBy? env n then
        unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {n} {imp}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k

  let required : Array Name := #[
    `Poincare4D.ActualOriginalResidualWhiskerLabels.originalCentralResidualPhaseNullityTarget_holds,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_marked_phase,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_meridian_latitude,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_meridian_radius,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_meridian_phase,
    `Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_deep_cap_legs,
    `Poincare4D.ActualIncomingNativeCutNextSpec.ieWLoop_null,
    `DifferentialGeometry.Topology.pathToCircle_nullhomotopic_iff,
    `DifferentialGeometry.Topology.square_boundary_homotopic,
    `Poincare4D.ActualCapCoordHemisphereIdentification.lowerHomeomorph_inverse_coordinate,
    `Poincare4D.ActualCapCoordHemisphereIdentification.upperHomeomorph_inverse_coordinate,
    `Poincare4D.ActualPhaseLiftCompression.phase_sub_two_pi,
    `Poincare4D.ActualPhaseLiftCompression.twoLiftCompressionMap,
    `Poincare4D.ActualIncomingJointCollar.jointCap_fixed,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_unit]
  for n in required do
    unless seen.contains n do throwError "Missing actual central phase dependency {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_OLD_HEMISPHERE_FEET_LATITUDE_RADIUS_PHASE_CHART_NULLITY_AND_CAP_LEG_CONJUGACY"
  liftIO <| IO.println "SCOPE_CENTRAL_PHASE_NULLITY_LEAF_ONLY_FULL_WHISKER_LABELS_CLEAN_ARCS_WHITNEY_FRAMING_DET_AND_ORIGINAL_UNPROVED"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {producers.size} LITERALS {literals.size} STD3 {allowed}"
