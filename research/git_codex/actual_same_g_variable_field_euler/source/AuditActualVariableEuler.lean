import ActualVariableEulerMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGVariableFieldEulerGate
theorem actual_from_data : ActualSameGVariableFieldEuler.actualVariableFieldEulerFromDataTarget :=
  ActualSameGVariableFieldEuler.actualVariableFieldEulerFromDataTarget_holds
theorem actual_full : ActualSameGVariableFieldEuler.actualVariableFieldEulerTarget :=
  ActualSameGVariableFieldEuler.actualVariableFieldEulerTarget_holds
end Poincare4D.ActualSameGVariableFieldEulerGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualVariableEulerTarget, `ActualVariableEulerTranslation,
    `ActualVariableEulerOperators, `ActualVariableEulerSplit, `ActualVariableEulerSum,
    `ActualVariableEulerMain, `AuditActualVariableEuler]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditActualVariableEuler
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
    `Poincare4D.ActualSameGVariableFieldEuler.actualVariableFieldEulerFromDataTarget_holds,
    `Poincare4D.ActualSameGVariableFieldEuler.actualVariableFieldEulerTarget_holds]
  let targets : Array Name := #[
    `Poincare4D.ActualSameGVariableFieldEuler.actualVariableFieldEulerFromDataTarget,
    `Poincare4D.ActualSameGVariableFieldEuler.actualVariableFieldEulerTarget]
  for i in [:producers.size] do
    let n := producers[i]!
    let some ci := env.find? n | throwError "Missing producer {n}"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed exact frozen raw type {n}"
    liftIO <| IO.println s!"SUPPLIED {n} {targets[i]!}"
  let opName := `Poincare4D.ActualSameGVariableFieldEuler.actualVariableHitOperator
  let totalName := `Poincare4D.ActualSameGVariableFieldEuler.actualVariableHitTotal
  let some (.defnInfo op) := env.find? opName | throwError "Missing intrinsic actual operator"
  let some (.defnInfo total) := env.find? totalName | throwError "Missing actual hit finsum"
  let opUses := op.value.getUsedConstants
  let totalUses := total.value.getUsedConstants
  let must : Array Name := #[`Poincare4D.ActualSameGPushOffNativeSign.actualNormalRead,
    `Submodule.mkQ, `mfderiv, `Poincare4D.ActualSameGVariablePushOffCollisions.fieldPush]
  for n in must do
    unless opUses.contains n do throwError "Actual operator lost true derivative component {n}"
  let mut transported := false
  for n in opUses do
    if n.toString == "tangentTransport" || n.toString.endsWith ".tangentTransport" then
      transported := true
  unless transported do throwError "Actual operator lost actual tangentTransport"
  let forbidden : Array Name := #[`Poincare4D.ActualSameGGlobalSignedPushOff.hitNativeOperator,
    `Poincare4D.ActualSameGGlobalSignedPushOff.originalNativeTag,
    `Poincare4D.ActualSameGGlobalPushOff.indexedSourcePair,
    `Poincare4D.ComplexNormalIndex.normalIndex,
    `Poincare4D.ActualSameGPushOffNativeSign.leftNativeOperator,
    `Poincare4D.ActualSameGPushOffNativeSign.rightNativeOperator]
  for n in forbidden do
    if opUses.contains n then throwError "Actual operator defined by old label/tag/operator {n}"
  unless totalUses.contains opName && totalUses.contains `Poincare4D.ActualSameGPushOffNativeSign.nativeSign do
    throwError "Actual total is not from native signs of the actual hit derivative"
  liftIO <| IO.println "INTRINSIC_ACTUAL_OPERATOR true_fieldPush_mfderiv actual_tangentTransport quotient actualNormalRead NO_LABEL_TAG"
  liftIO <| IO.println "ACTUAL_HIT_TOTAL literal_variableSourceHits nativeSign_actualVariableHitOperator"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers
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
    `Poincare4D.ActualSameGVariableFieldEuler.native_translation_derivative,
    `Poincare4D.ActualSameGVariableFieldEuler.source_translation_mfderiv,
    `Poincare4D.ActualSameGVariableFieldEuler.eventual_native_derivative,
    `Poincare4D.ActualSameGVariableFieldEuler.fieldPush_mdifferentiable,
    `Poincare4D.ActualSameGVariableFieldEuler.variable_left_eventually,
    `Poincare4D.ActualSameGVariableFieldEuler.variable_right_eventually,
    `Poincare4D.ActualSameGVariableFieldEuler.variable_left_derivative,
    `Poincare4D.ActualSameGVariableFieldEuler.variable_right_derivative,
    `Poincare4D.ActualSameGVariableFieldEuler.actual_operator_diagonal,
    `Poincare4D.ActualSameGVariableFieldEuler.actual_operator_left,
    `Poincare4D.ActualSameGVariableFieldEuler.actual_operator_right,
    `Poincare4D.ActualSameGVariableFieldEuler.actual_operator_fixed,
    `Poincare4D.ActualSameGVariableFieldEuler.zeroVariableHit,
    `Poincare4D.ActualSameGVariableFieldEuler.fixedVariableHit,
    `Poincare4D.ActualSameGVariableFieldEuler.sourceSplitMap,
    `Poincare4D.ActualSameGVariableFieldEuler.sourceSplitMap_injective,
    `Poincare4D.ActualSameGVariableFieldEuler.sourceSplitMap_surjective,
    `Poincare4D.ActualSameGVariableFieldEuler.sourceSplitEquiv,
    `Poincare4D.ActualSameGVariableFieldEuler.sourceSplitEquiv_inl,
    `Poincare4D.ActualSameGVariableFieldEuler.sourceSplitEquiv_inr,
    `Poincare4D.ActualSameGVariableFieldEuler.actual_variable_det_nonzero,
    `Poincare4D.ActualSameGVariableFieldEuler.actual_variable_native_total,
    `Poincare4D.ActualSameGVariableFieldEuler.actualVariableHitOperator,
    `Poincare4D.ActualSameGVariableFieldEuler.actualVariableHitTotal,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variablePushOffCollisionsFromDataTarget_holds,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_collision_iff,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_physical_disjoint,
    `Poincare4D.ActualSameGVariablePushOffCollisions.zero_source_original_unique,
    `Poincare4D.ActualSameGGlobalSignedPushOff.globalSignedPushOffFromDataTarget_holds,
    `Poincare4D.ActualSameGGlobalSignedPushOff.globalHitNativeSum_of_signs,
    `Poincare4D.ActualSameGGlobalSignedPushOff.sourceHitEquiv,
    `Poincare4D.ActualSameGGlobalSignedPushOff.nativePushBounds_of_global,
    `Poincare4D.ActualSameGGlobalPushOff.sameGGlobalPushOffTarget_holds,
    `Poincare4D.ActualSameGGlobalPushOff.global_collision_from_room,
    `Poincare4D.ActualSameGGlobalPushOff.indexed_sources_injective,
    `Poincare4D.ActualSameGPushOffNativeSign.native_left_operator,
    `Poincare4D.ActualSameGPushOffNativeSign.native_right_operator,
    `Poincare4D.ActualSameGPushOffNativeSign.actualNormalRead,
    `Poincare4D.ActualSameGPushOffNativeSign.native_left_push_chart,
    `Poincare4D.ActualSameGPushOffNativeSign.native_right_push_chart,
    `Poincare4D.ActualSameGPushOffNativeSign.actual_same_g_push_native_sign,
    `Poincare4D.ActualOrientedPlumbingSigns.actual_jet_sign_product,
    `Poincare4D.ActualSameGVariablePushOffDiagonal.variable_diagonal_operator,
    `Poincare4D.ActualSameGVariablePushOffDiagonal.variable_ambient_derivative,
    `Poincare4D.ActualSameGVariablePushOffDiagonal.variable_native_derivative,
    `Poincare4D.ActualSameGVariablePushOffDiagonal.graph_native_derivative,
    `Poincare4D.ActualBoundaryIntegerDegreeBridge.actual_normal_index_integer,
    `Poincare4D.ActualBoundaryIntegerDegreeBridge.normalIndexIntegerTarget_holds,
    `Poincare4D.ActualBoundaryIntegerDegreeBridge.boundaryWindingIntegerTarget_holds,
    `Poincare4D.ActualBoundaryIntegerDegreeBridge.turnWindingNativeTarget_holds,
    `Poincare4D.ActualBoundaryIntegerDegreeBridge.boundary_angle_eq_phaseTurns,
    `Poincare4D.ActualBoundaryIntegerDegreeBridge.mapped_base_loop,
    `Poincare4D.CircleDegreeWinding.normalIndex_eq_boundaryWinding]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
