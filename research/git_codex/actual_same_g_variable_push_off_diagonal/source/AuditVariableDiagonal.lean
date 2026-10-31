import VariableDiagonalMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGVariablePushOffDiagonalGate
theorem actual_operator_raw : Poincare4D.ActualSameGVariablePushOffDiagonal.sameGVariableDiagonalOperatorTarget :=
  Poincare4D.ActualSameGVariablePushOffDiagonal.actual_variable_diagonal_operator
theorem actual_consequence_raw : Poincare4D.ActualSameGVariablePushOffDiagonal.sameGVariableDiagonalTarget :=
  Poincare4D.ActualSameGVariablePushOffDiagonal.actual_variable_diagonal
end Poincare4D.ActualSameGVariablePushOffDiagonalGate
#print axioms Poincare4D.ActualSameGVariablePushOffDiagonalGate.actual_operator_raw
#print axioms Poincare4D.ActualSameGVariablePushOffDiagonalGate.actual_consequence_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`VariableDiagonalTarget,`VariableDiagonalCore,
    `VariableDiagonalTransverse,`VariableDiagonalMain,`AuditVariableDiagonal]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditVariableDiagonal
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
  let mut stack : Array Name := #[`Poincare4D.ActualSameGVariablePushOffDiagonal.actual_variable_diagonal_operator,
    `Poincare4D.ActualSameGVariablePushOffDiagonal.actual_variable_diagonal]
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
    `Poincare4D.ActualSameGVariablePushOffDiagonal.variablePush, `Poincare4D.ActualSameGVariablePushOffDiagonal.diagonalNativeOperator, `Poincare4D.ActualSameGVariablePushOffDiagonal.actualDiagonalTransverse, `Poincare4D.ActualSameGVariablePushOffDiagonal.normalGraph, `Poincare4D.ActualSameGVariablePushOffDiagonal.graph_hasFDeriv, `Poincare4D.ActualSameGVariablePushOffDiagonal.graph_native_derivative, `Poincare4D.ActualSameGVariablePushOffDiagonal.variable_physical, `Poincare4D.ActualSameGVariablePushOffDiagonal.variable_ambient_derivative, `Poincare4D.ActualSameGVariablePushOffDiagonal.variable_native_derivative, `Poincare4D.ActualSameGVariablePushOffDiagonal.variable_diagonal_operator, `Poincare4D.ActualSameGVariablePushOffDiagonal.actualVariableDiagonalData, `Poincare4D.ActualSameGVariablePushOffDiagonal.variable_native_difference, `Poincare4D.ActualSameGVariablePushOffDiagonal.variable_transverse_iff_surjective, `Poincare4D.ActualSameGVariablePushOffDiagonal.native_surjective_iff_det, `Poincare4D.ActualSameGVariablePushOffDiagonal.variable_transverse_iff_det, `Poincare4D.ActualSameGPushOffNativeSign.actualFreeJet, `Poincare4D.ActualSameGPushOffNativeSign.actualNormalRead, `Poincare4D.ActualSameGPushOffNativeSign.native_freeJet_actual, `Poincare4D.ActualSameGPushOffNativeSign.native_normal_read_mk, `Poincare4D.ActualSameGPushOffNativeSign.native_G_mdiff, `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.zero, `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.source_sub, `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.smooth, `Poincare4D.ActualDoublePointNormalForm.nativeDifference]
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualSameGVariablePushOffDiagonal.sameGVariableDiagonalOperatorTarget_holds,`Poincare4D.ActualSameGVariablePushOffDiagonal.sameGVariableDiagonalOperatorTarget),
    (`Poincare4D.ActualSameGVariablePushOffDiagonal.sameGVariableDiagonalTarget_holds,`Poincare4D.ActualSameGVariablePushOffDiagonal.sameGVariableDiagonalTarget)]
  for (producer,target) in pairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed frozen exact target type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
