import ExpandedSphereResidualMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualExpandedSphereResidualGate
theorem checked_raw : ActualExpandedSphereResidualLedger.expandedSphereResidualLedgerTarget :=
  ActualExpandedSphereResidualLedger.actual_expanded_sphere_residual_ledger
end Poincare4D.ActualExpandedSphereResidualGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ExpandedSphereResidualTarget,`ExpandedSphereCapValues,`ExpandedSphereBranchEquiv,`ExpandedSpherePartition,`ExpandedSphereControls,`ExpandedSphereResidualCore,`ExpandedSphereResidualMain,`AuditExpandedSphereResidual]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditExpandedSphereResidual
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
    unless modules.getD m 0 > 0 do throwError "Missing actual owned module {m}"
  let producers : Array Name := #[`Poincare4D.ActualExpandedSphereResidualLedger.actual_expanded_sphere_residual_ledger]
  let targets : Array Name := #[`Poincare4D.ActualExpandedSphereResidualLedger.expandedSphereResidualLedgerTarget]
  let literals : Array Name := #[`Poincare4D.ActualExpandedSphereResidualLedger.actual_expanded_sphere_residual_ledger_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer {producers[i]!}"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing exact raw {targets[i]!}"
    let expected ←liftTermElabM <| Meta.forallTelescope ti.type fun xs _ =>
      Meta.mkForallFVars xs (mkAppN (mkConst targets[i]!) xs)
    unless (←liftTermElabM <| Meta.isDefEq ci.type expected) do
      throwError "Changed EXACT complete parameterized raw producer type {producers[i]!}"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    if i < literals.size then
      let some li := env.find? literals[i]! | throwError "Missing complete literal"
      let literalExpected ←liftTermElabM <| Meta.forallTelescope ti.type fun xs _ =>
        Meta.mkForallFVars xs (mkAppN ti.value xs)
      unless (←liftTermElabM <| Meta.isDefEq li.type literalExpected) do
        throwError "Changed FULL native/source/parameter literal {literals[i]!}"
      liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let roots : Array Name := producers ++ literals
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Unproved actual closure axiom {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Mathematical implementedBy {n}: {impl}"
        liftIO <| IO.println s!"INHERITED_RUNTIME_MAPPING {n} {impl}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualExpandedSphereResidualLedger.expandedSphereResidualLedgerTarget_holds,`Poincare4D.ActualExpandedSphereResidualLedger.common_masked_parameter_control,`Poincare4D.ActualExpandedSphereResidualLedger.branchHitEquiv,`Poincare4D.ActualExpandedSphereResidualLedger.assembleExpandedIncidences,`Poincare4D.ActualExpandedSphereResidualLedger.lower_core_cap_value,`Poincare4D.ActualExpandedSphereResidualLedger.upper_core_cap_value,`Poincare4D.ActualExpandedSphereResidualLedger.closed_lower_core_coordinate,`Poincare4D.ActualExpandedSphereResidualLedger.closed_upper_core_coordinate,`Poincare4D.ActualMaskedCapSphereFeet.actual_masked_cap_sphere_feet,`Poincare4D.ActualCapCoordHemisphereIdentification.lower_capCoord_injective,`Poincare4D.ActualCapCoordHemisphereIdentification.upperHomeomorph_forward,`Poincare4D.ActualSelectedTwoCapNoncapLedger.actual_selected_two_cap_noncap_ledger,`Poincare4D.ActualExpandedOpposingAnnulus.actual_expanded_opposing_annulus,`Poincare4D.ActualReservedUnitPhysicalAvoidance.actual_reserved_unit_physical_avoidance,`Poincare4D.ActualSameGMixedHitContinuation.maskedParallel_joint_smooth,`Poincare4D.ActualSameGMixedHitContinuation.maskedParallel_zero,`Poincare4D.ActualMaskedTwoCapSphere.maskedParallel_literal_collar]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ENTIRE_ACTUAL_SPHERE_X_EXPANDED_OPPOSING_SOURCE_OPTION_SUM_BIJECTION_FIXED_UNIT_AND_NONZERO_PHYSICAL_INJECTION_EMPTY_OLD_INDEX_ALLOWED_SAME_CAP_G_CHI_E_R_PROFILES"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {producers.size} FULL_LITERALS {literals.size} WHOLE_SPHERE_LEDGER_TARGETS 1 ORIGINAL_TARGETS 0 STD3 {allowed}"
