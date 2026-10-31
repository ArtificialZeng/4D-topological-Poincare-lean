import OriginalGlobalPushOffConsumer
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalGlobalPushOffGate
theorem actual_fromReady : ActualOriginalGlobalPushOff.originalGlobalPushOffFromReadyTarget :=
  ActualOriginalGlobalPushOff.originalGlobalPushOffFromReadyTarget_holds
theorem actual_pair : ActualOriginalGlobalPushOff.originalGlobalPushOffPairTarget :=
  ActualOriginalGlobalPushOff.originalGlobalPushOffPairTarget_holds
theorem actual_forget : ActualOriginalGlobalPushOff.originalGlobalPushOffForgetTarget :=
  ActualOriginalGlobalPushOff.originalGlobalPushOffForgetTarget_holds
theorem actual_pair_forget : ActualOriginalGlobalPushOff.originalGlobalPushOffPairForgetTarget :=
  ActualOriginalGlobalPushOff.originalGlobalPushOffPairForgetTarget_holds
end Poincare4D.ActualOriginalGlobalPushOffGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalGlobalPushOffTarget, `OriginalGlobalPushOffCore,
    `OriginalGlobalPushOffMain, `OriginalGlobalPushOffConsumer, `AuditOriginalGlobalPushOff]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalGlobalPushOff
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
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffFromReadyTarget_holds,
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffPairTarget_holds,
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffForgetTarget_holds,
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffPairForgetTarget_holds]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffFromReadyTarget,
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffPairTarget,
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffForgetTarget,
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffPairForgetTarget]
  for i in [:producers.size] do
    let n := producers[i]!
    let some ci := env.find? n | throwError "Missing producer {n}"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed exact frozen raw type {n}"
    liftIO <| IO.println s!"SUPPLIED {n} {targets[i]!}"
  let literals : Array Name := #[
    `Poincare4D.ActualOriginalGlobalPushOff.original_global_push_off_ready_literal,
    `Poincare4D.ActualOriginalGlobalPushOff.original_global_push_off_pair_literal]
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
    `Poincare4D.ActualOriginalGlobalPushOff.restrictGlobalPushOffData,
    `Poincare4D.ActualOriginalGlobalPushOff.whole_disk_image_in_realization,
    `Poincare4D.ActualOriginalGlobalPushOff.normalizedRealizedWithGlobalPushOff_of_global,
    `Poincare4D.ActualOriginalGlobalPushOff.normalizedRealizedWithGlobalPushOff_forget,
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffFromReady_of_global,
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffPair_of_global,
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffForget,
    `Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffPairForget,
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPairTarget_holds,
    `Poincare4D.ActualOriginalRoundMarkerPullback.normalizedRealizedWithRoundMarkerPullback_of_marker,
    `Poincare4D.ActualRealizedPlumbingCut.RealizedCut.realization_mk,
    `Poincare4D.ActualSameGGlobalPushOff.sameGGlobalPushOffTarget_holds,
    `Poincare4D.ActualSameGGlobalPushOff.global_collision_from_room,
    `Poincare4D.ActualSameGGlobalPushOff.indexed_sources_injective,
    `Poincare4D.ActualSameGGlobalPushOff.global_hits_eq_range,
    `Poincare4D.ActualSameGGlobalPushOff.global_physical_eq_union,
    `Poincare4D.ActualSameGGlobalPushOff.global_source_finite,
    `Poincare4D.ActualSameGGlobalPushOff.global_source_count,
    `Poincare4D.ActualSameGPushOffAggregate.physical_union_finite,
    `Poincare4D.ActualSameGPushOffAggregate.physical_union_count_of_cells,
    `Poincare4D.ActualSameGPushOffCells.sameGPushOffCellsTarget_holds,
    `Poincare4D.ActualRoundMarkerPullback.roundMarkerPullbackTarget_holds]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
