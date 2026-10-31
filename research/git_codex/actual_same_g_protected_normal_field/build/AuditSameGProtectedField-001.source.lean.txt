import SameGProtectedFieldMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGProtectedNormalFieldGate
theorem actual_field_raw : Poincare4D.ActualSameGProtectedNormalField.sameGProtectedNormalFieldTarget :=
  Poincare4D.ActualSameGProtectedNormalField.actual_same_g_protected_normal_field
end Poincare4D.ActualSameGProtectedNormalFieldGate
#print axioms Poincare4D.ActualSameGProtectedNormalFieldGate.actual_field_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SameGProtectedFieldTarget,`SameGProtectedFieldSeed,
    `SameGProtectedFieldRegular,`SameGProtectedFieldCore,`SameGProtectedFieldMain,
    `AuditSameGProtectedField]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditSameGProtectedField
    if owned.contains m then
      let axs ← collectAxioms name
      unless axs.all allowed.contains do throwError "Nonstandard axioms {name}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unsafe/unproved/partial/implemented owned declaration {name}"
      count := count+1
      if isPrivateName name then priv := priv+1
      if name.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {name} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualSameGProtectedNormalField.actual_same_g_protected_normal_field]
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Unknown closure constant {name}"
      if ci.isUnsafe then throwError "Unsafe closure constant {name}"
      let values : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in values.push ci.type do
        for c in e.getUsedConstants do
          unless seen.contains c do stack := stack.push c
  let required : Array Name := #[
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
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualSameGProtectedNormalField.sameGProtectedNormalFieldTarget_holds,
     `Poincare4D.ActualSameGProtectedNormalField.sameGProtectedNormalFieldTarget)]
  for (producer,target) in pairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed frozen exact target type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
