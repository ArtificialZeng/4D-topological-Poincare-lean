import SameGPushNativeMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGPushOffNativeSignProofGate
theorem actual_operator_raw : Poincare4D.ActualSameGPushOffNativeSign.sameGPushNativeOperatorTarget :=
  Poincare4D.ActualSameGPushOffNativeSign.actual_same_g_push_native_operator
theorem actual_sign_raw : Poincare4D.ActualSameGPushOffNativeSign.sameGPushNativeSignTarget :=
  Poincare4D.ActualSameGPushOffNativeSign.actual_same_g_push_native_sign
end Poincare4D.ActualSameGPushOffNativeSignProofGate
#print axioms Poincare4D.ActualSameGPushOffNativeSignProofGate.actual_operator_raw
#print axioms Poincare4D.ActualSameGPushOffNativeSignProofGate.actual_sign_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SameGPushNativeRooms, `SameGPushNativeCalculus, `SameGPushNativePlaneCalculus, `SameGPushNativeFreeDifferential, `SameGPushNativePushDifferential, `SameGPushNativeCore, `SameGPushNativeSign, `SameGPushNativeMain, `AuditSameGPushNativeProof]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSameGPushNativeProof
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
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualSameGPushOffNativeSign.actual_same_g_push_native_operator,
    `Poincare4D.ActualSameGPushOffNativeSign.actual_same_g_push_native_sign]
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
    `Poincare4D.ActualSameGPushOffNativeSign.actualFreeJet,
    `Poincare4D.ActualSameGPushOffNativeSign.actualNormalRead,
    `Poincare4D.ActualSameGPushOffNativeSign.leftNativeOperator,
    `Poincare4D.ActualSameGPushOffNativeSign.rightNativeOperator,
    `Poincare4D.ActualSameGPushOffNativeSign.native_left_eq,
    `Poincare4D.ActualSameGPushOffNativeSign.native_right_eq,
    `Poincare4D.ActualSameGPushOffNativeSign.native_chart_derivative,
    `Poincare4D.ActualSameGPushOffNativeSign.native_plane_chart_derivative,
    `Poincare4D.ActualSameGPushOffNativeSign.native_G_mdiff,
    `Poincare4D.ActualSameGPushOffNativeSign.native_left_G_chart_derivative,
    `Poincare4D.ActualSameGPushOffNativeSign.native_right_G_chart_derivative,
    `Poincare4D.ActualSameGPushOffNativeSign.native_freeJet_actual,
    `Poincare4D.ActualSameGPushOffNativeSign.native_left_free_chart,
    `Poincare4D.ActualSameGPushOffNativeSign.native_right_free_chart,
    `Poincare4D.ActualSameGPushOffNativeSign.native_chart_transport,
    `Poincare4D.ActualSameGPushOffNativeSign.native_left_push_chart,
    `Poincare4D.ActualSameGPushOffNativeSign.native_right_push_chart,
    `Poincare4D.ActualSameGPushOffNativeSign.native_normal_read_mk,
    `Poincare4D.ActualSameGPushOffNativeSign.native_left_operator,
    `Poincare4D.ActualSameGPushOffNativeSign.native_right_operator,
    `Poincare4D.ActualSameGPushOffNativeSign.native_inverse_det_product,
    `Poincare4D.ActualSameGPushOffNativeSign.native_inverse_sign,
    `Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion.jets,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.left_matches,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.right_matches,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.source_interior,
    `Poincare4D.ActualNormalTransition.trueNormalQuotientEquiv_mk,
    `Poincare4D.ActualOrientedPlumbingSigns.actual_jet_sign_product]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let targetPairs : Array (Name × Name) := #[
    (`Poincare4D.ActualSameGPushOffNativeSign.sameGPushNativeOperatorTarget_holds,
      `Poincare4D.ActualSameGPushOffNativeSign.sameGPushNativeOperatorTarget),
    (`Poincare4D.ActualSameGPushOffNativeSign.sameGPushNativeSignTarget_holds,
      `Poincare4D.ActualSameGPushOffNativeSign.sameGPushNativeSignTarget)]
  for (producer,target) in targetPairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed exact raw type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {targetPairs.size}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} STD3 {allowed}"
