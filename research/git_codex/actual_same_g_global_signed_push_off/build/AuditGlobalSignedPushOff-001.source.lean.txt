import GlobalSignedPushOffMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGGlobalSignedPushOffGate
theorem actual_from_data : ActualSameGGlobalSignedPushOff.globalSignedPushOffFromDataTarget :=
  ActualSameGGlobalSignedPushOff.globalSignedPushOffFromDataTarget_holds
theorem actual_full : ActualSameGGlobalSignedPushOff.sameGGlobalSignedPushOffTarget :=
  ActualSameGGlobalSignedPushOff.sameGGlobalSignedPushOffTarget_holds
end Poincare4D.ActualSameGGlobalSignedPushOffGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`GlobalSignedPushOffTarget, `GlobalSignedPushOffBounds,
    `GlobalSignedPushOffHits, `GlobalSignedPushOffSum, `GlobalSignedPushOffMain,
    `AuditGlobalSignedPushOff]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditGlobalSignedPushOff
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
    `Poincare4D.ActualSameGGlobalSignedPushOff.globalSignedPushOffFromDataTarget_holds,
    `Poincare4D.ActualSameGGlobalSignedPushOff.sameGGlobalSignedPushOffTarget_holds]
  let targets : Array Name := #[
    `Poincare4D.ActualSameGGlobalSignedPushOff.globalSignedPushOffFromDataTarget,
    `Poincare4D.ActualSameGGlobalSignedPushOff.sameGGlobalSignedPushOffTarget]
  for i in [:producers.size] do
    let n := producers[i]!
    let some ci := env.find? n | throwError "Missing producer {n}"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed exact frozen raw type {n}"
    liftIO <| IO.println s!"SUPPLIED {n} {targets[i]!}"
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
    `Poincare4D.ActualOrientedPlumbingSigns.actual_jet_sign_product,
    `Poincare4D.ActualSameGGlobalSignedPushOff.nativePushBounds_of_global,
    `Poincare4D.ActualSameGGlobalSignedPushOff.sourceHitMap,
    `Poincare4D.ActualSameGGlobalSignedPushOff.sourceHitMap_injective,
    `Poincare4D.ActualSameGGlobalSignedPushOff.sourceHitMap_surjective,
    `Poincare4D.ActualSameGGlobalSignedPushOff.sourceHitEquiv,
    `Poincare4D.ActualSameGGlobalSignedPushOff.sourceHitEquiv_val,
    `Poincare4D.ActualSameGGlobalSignedPushOff.sourceHitEquiv_inverse,
    `Poincare4D.ActualSameGGlobalSignedPushOff.hitNativeOperator,
    `Poincare4D.ActualSameGGlobalSignedPushOff.hitNativeOperator_left,
    `Poincare4D.ActualSameGGlobalSignedPushOff.hitNativeOperator_right,
    `Poincare4D.ActualSameGGlobalSignedPushOff.hitNativeOperator_nonzero,
    `Poincare4D.ActualSameGGlobalSignedPushOff.hitNativeSign_of_native_signs,
    `Poincare4D.ActualSameGGlobalSignedPushOff.globalHitNativeSum,
    `Poincare4D.ActualSameGGlobalSignedPushOff.globalHitNativeSum_of_signs,
    `Poincare4D.ActualSameGPushOffNativeSign.actual_same_g_push_native_sign,
    `Poincare4D.ActualSameGPushOffNativeSign.sameGPushNativeSignTarget_holds,
    `Poincare4D.ActualSameGPushOffNativeSign.sameGPushNativeOperatorTarget_holds,
    `Poincare4D.ActualSameGGlobalPushOff.sameGGlobalPushOffTarget_holds,
    `Poincare4D.ActualSameGGlobalPushOff.global_collision_from_room,
    `Poincare4D.ActualSameGGlobalPushOff.global_hits_eq_range,
    `Poincare4D.ActualSameGGlobalPushOff.indexed_sources_injective,
    `Poincare4D.ActualSameGGlobalPushOff.global_physical_eq_union,
    `Poincare4D.ActualSameGGlobalPushOff.global_source_count,
    `Poincare4D.ActualSameGPushOffAggregate.physical_index_injective_of_cells,
    `Poincare4D.ActualSameGPushOffAggregate.physical_union_count_of_cells,
    `Poincare4D.ActualSameGPushOffCells.sameGPushOffCellsTarget_holds]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
