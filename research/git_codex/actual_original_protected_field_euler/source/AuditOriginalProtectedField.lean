import OriginalProtectedFieldConsumer
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalProtectedFieldEulerGate
theorem actual_fromReady : ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerFromReadyTarget :=
  ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerFromReadyTarget_holds
theorem actual_pair : ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairTarget :=
  ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairTarget_holds
theorem actual_forget : ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerForgetTarget :=
  ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerForgetTarget_holds
theorem actual_pair_forget : ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairForgetTarget :=
  ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairForgetTarget_holds
end Poincare4D.ActualOriginalProtectedFieldEulerGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalProtectedFieldTarget, `OriginalProtectedFieldCore,
    `OriginalProtectedFieldMain, `OriginalProtectedFieldConsumer, `AuditOriginalProtectedField]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalProtectedField
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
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
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerFromReadyTarget_holds,
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairTarget_holds,
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerForgetTarget_holds,
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairForgetTarget_holds]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerFromReadyTarget,
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairTarget,
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerForgetTarget,
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairForgetTarget]
  for i in [:producers.size] do
    let n := producers[i]!
    let some ci := env.find? n | throwError "Missing producer {n}"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed exact frozen raw type {n}"
    liftIO <| IO.println s!"SUPPLIED {n} {targets[i]!}"
  let literals : Array Name := #[
    `Poincare4D.ActualOriginalProtectedFieldEuler.original_protected_field_euler_ready_literal,
    `Poincare4D.ActualOriginalProtectedFieldEuler.original_protected_field_euler_pair_literal]
  for i in [:literals.size] do
    let some ci := env.find? literals[i]! | throwError "Missing literal consumer"
    let some ti := env.find? targets[i]! | throwError "Missing frozen target"
    let .defnInfo td := ti | throwError "Raw target is not a definition"
    unless (← liftTermElabM <| Meta.isDefEq ci.type td.value) do
      throwError "Literal consumer changed exact expanded raw type"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure constant {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualOriginalProtectedFieldEuler.normalizedRealizedWithProtectedFieldEuler_of_field,
    `Poincare4D.ActualOriginalProtectedFieldEuler.normalizedRealizedWithProtectedFieldEuler_forget,
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerFromReady_of_field,
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPair_of_field,
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerForget,
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairForget,
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffPairTarget_holds,
    `Poincare4D.ActualOriginalGlobalPushOff.normalizedRealizedWithGlobalPushOff_of_global,
    `Poincare4D.ActualOriginalGlobalPushOff.whole_disk_image_in_realization,
    `Poincare4D.ActualOriginalGlobalPushOff.restrictGlobalPushOffData,
    `Poincare4D.ActualRealizedPlumbingCut.RealizedCut.realization_mk,
    `Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationFromPhysicalTarget_holds,
    `Poincare4D.ActualSameGProtectedNormalField.actual_same_g_protected_normal_field,

    `Poincare4D.ActualSameGProtectedNormalField.exists_actual_seed,
    `Poincare4D.ActualSameGProtectedNormalField.exists_regular_seed_field,
    `Poincare4D.ActualSameGProtectedNormalField.regular_field_small,
    `Poincare4D.ActualSameGProtectedNormalField.regular_field_feet,
    `Poincare4D.ActualSameGProtectedNormalField.regular_field_boundary,
    `Poincare4D.ActualSameGProtectedNormalField.regular_field_boundary_nonzero,
    `Poincare4D.ActualSameGProtectedNormalField.regular_field_constraints,
    `Poincare4D.ActualSameGProtectedNormalField.protected_boundary_loop_eq,
    `Poincare4D.ActualSameGProtectedNormalField.protected_boundary_integer,
    `Poincare4D.ActualSameGProtectedNormalField.sameGProtectedNormalFieldTarget_holds,
    `Poincare4D.ActualOriginalNormalGermFootInputs.normalGermFootInputsTarget_holds,
    `Poincare4D.ActualOriginalNormalGermFootInputs.normalGerm_smooth,
    `Poincare4D.ActualOriginalNormalGermFootInputs.normalGerm_ne_zero,
    `Poincare4D.ActualOriginalNormalGermFootInputs.normalGerm_circle,
    `Poincare4D.ActualOriginalNormalGermFootInputs.wholeSourceFeet_compact,
    `Poincare4D.ActualOriginalNormalGermFootInputs.wholeSourceFeet_interior,
    `Poincare4D.ActualOriginalNormalGermFootInputs.wholeSourceFeet_disjoint_circle,
    `Poincare4D.ActualProtectedBoundaryNormalSeed.protectedBoundarySeedTarget_holds,
    `Poincare4D.ActualProtectedBoundaryNormalSeed.exists_boundary_foot_cutoff,
    `Poincare4D.ActualProtectedBoundaryNormalSeed.masked_germ_smooth,
    `Poincare4D.ActualProtectedBoundaryNormalSeed.masked_germ_bound,
    `Poincare4D.ActualRelativeProtectedNormalField.actual_protected_finite_normal_field,
    `Poincare4D.ActualRelativeProtectedNormalField.protectedNormalMaskTarget_holds,
    `Poincare4D.ActualRelativeProtectedNormalField.protectedFiniteNormalFieldTarget_holds,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.relativeFiniteNormalRegularizationTarget_holds,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.exists_small_regular_parameter,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.derivative_at_actual_zero,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.compact_zero_finite,
    `DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph,
    `Poincare4D.ActualSameGVariableFieldEuler.actualVariableFieldEulerFromDataTarget_holds,
    `Poincare4D.ActualSameGVariableFieldEuler.actualVariableHitOperator,
    `Poincare4D.ActualSameGVariableFieldEuler.actualVariableHitTotal,
    `Poincare4D.ActualSameGVariableFieldEuler.sourceSplitEquiv,
    `Poincare4D.ActualSameGVariableFieldEuler.variable_left_derivative,
    `Poincare4D.ActualSameGVariableFieldEuler.variable_right_derivative,
    `Poincare4D.ActualSameGVariableFieldEuler.actual_variable_native_total,
    `Poincare4D.ActualSameGVariableFieldEuler.actual_variable_det_nonzero,
    `Poincare4D.ActualBoundaryIntegerDegreeBridge.actual_normal_index_integer,
    `Poincare4D.ActualPrescribedGammaNonlinearWinding.scaledReading_winding,
    `Poincare4D.ActualPrescribedGammaComplementHomotopy.prescribedGammaComplementTarget_holds,
    `Poincare4D.ActualPrescribedGammaComplementHomotopy.graph_eq_fibre,
    `Poincare4D.ActualPrescribedGammaComplementHomotopy.graph_terminal,
    `Poincare4D.ActualPrescribedGammaComplementHomotopy.ambient_graph_in_complement,
    `Poincare4D.ActualPrescribedGammaComplementHomotopy.gammaComplementPath]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    let some mid := env.getModuleIdxFor? n | throwError "Supplier without actual module {n}"
    liftIO <| IO.println s!"SUPPLIER_MODULE {n} {env.header.moduleNames[mid.toNat]!}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {targets.size} LITERALS {literals.size} STD3 {allowed}"
