import PushOffAggregateMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGPushOffAggregateGate
theorem actual_from_cells : ActualSameGPushOffAggregate.pushOffAggregateFromCellsTarget :=
  ActualSameGPushOffAggregate.pushOffAggregateFromCellsTarget_holds
theorem actual_unconditional : ActualSameGPushOffAggregate.pushOffAggregateActualTarget :=
  ActualSameGPushOffAggregate.pushOffAggregateActualTarget_holds
end Poincare4D.ActualSameGPushOffAggregateGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PushOffAggregateTarget, `PushOffAggregateCore, `PushOffAggregateMain, `AuditPushOffAggregate]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditPushOffAggregate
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
    `Poincare4D.ActualSameGPushOffAggregate.pushOffAggregateFromCellsTarget_holds,
    `Poincare4D.ActualSameGPushOffAggregate.pushOffAggregateActualTarget_holds]
  let targets : Array Name := #[
    `Poincare4D.ActualSameGPushOffAggregate.pushOffAggregateFromCellsTarget,
    `Poincare4D.ActualSameGPushOffAggregate.pushOffAggregateActualTarget]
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
    `Poincare4D.ActualSameGPushOffAggregate.physical_index_mem,
    `Poincare4D.ActualSameGPushOffAggregate.physical_index_range,
    `Poincare4D.ActualSameGPushOffAggregate.physical_index_injective_of_cells,
    `Poincare4D.ActualSameGPushOffAggregate.physical_union_finite,
    `Poincare4D.ActualSameGPushOffAggregate.physical_union_count_of_cells,
    `Poincare4D.ActualSameGPushOffCells.sameGPushOffCellsTarget_holds,
    `Poincare4D.ActualSameGPushOffCells.SameGPushOffCellsData.physical_distinct,
    `Poincare4D.ActualSameGPushOffCells.SameGPushOffCellsData.cross_disjoint,
    `Set.ncard_range_of_injective,
    `Nat.card_prod,
    `Fintype.card_bool,
    `Poincare4D.ActualSameGPushOffCells.actual_physical_distinct,
    `Poincare4D.ActualSameGPushOffCells.actual_cross_disjoint,
    `Poincare4D.ActualFinitePlumbingRooms.FinitePlumbingRooms.room_pairwise,
    `Poincare4D.OriginalRawGenericWhitneyFilling.IsolatedDoublePointPacket.representatives_finite]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
