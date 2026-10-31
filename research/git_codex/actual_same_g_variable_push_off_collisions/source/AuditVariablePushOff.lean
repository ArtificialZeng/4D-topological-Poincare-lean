import VariablePushOffMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGVariablePushOffCollisionsGate
theorem actual_from_data : ActualSameGVariablePushOffCollisions.variablePushOffCollisionsFromDataTarget :=
  ActualSameGVariablePushOffCollisions.variablePushOffCollisionsFromDataTarget_holds
theorem actual_full : ActualSameGVariablePushOffCollisions.sameGVariablePushOffCollisionsTarget :=
  ActualSameGVariablePushOffCollisions.sameGVariablePushOffCollisionsTarget_holds
end Poincare4D.ActualSameGVariablePushOffCollisionsGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`VariablePushOffTarget, `VariablePushOffZeros,
    `VariablePushOffClassification, `VariablePushOffCount, `VariablePushOffMain,
    `AuditVariablePushOff]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditVariablePushOff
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
    `Poincare4D.ActualSameGVariablePushOffCollisions.variablePushOffCollisionsFromDataTarget_holds,
    `Poincare4D.ActualSameGVariablePushOffCollisions.sameGVariablePushOffCollisionsTarget_holds]
  let targets : Array Name := #[
    `Poincare4D.ActualSameGVariablePushOffCollisions.variablePushOffCollisionsFromDataTarget,
    `Poincare4D.ActualSameGVariablePushOffCollisions.sameGVariablePushOffCollisionsTarget]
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
    `Poincare4D.ActualSameGVariablePushOffCollisions.field_left_endpoint,
    `Poincare4D.ActualSameGVariablePushOffCollisions.field_right_endpoint,
    `Poincare4D.ActualSameGVariablePushOffCollisions.field_at_self_pair_first,
    `Poincare4D.ActualSameGVariablePushOffCollisions.zero_source_original_unique,
    `Poincare4D.ActualSameGVariablePushOffCollisions.zero_cap_injective,
    `Poincare4D.ActualSameGVariablePushOffCollisions.field_values_at_collision,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_collision_iff_fixed,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_collision_iff,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_source_exact_fixed,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_source_exact,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_source_disjoint_fixed,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_source_disjoint,
    `Poincare4D.ActualSameGVariablePushOffCollisions.fst_diagonalZeros,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_physical_exact,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_physical_disjoint,
    `Poincare4D.ActualSameGVariablePushOffCollisions.diagonalZeros_count,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_source_finite,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_physical_finite,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_source_count,
    `Poincare4D.ActualSameGVariablePushOffCollisions.variable_physical_count,
    `Poincare4D.OriginalRawGenericWhitneyFilling.IsolatedDoublePointPacket.representative_orbits,
    `Poincare4D.OriginalRawGenericWhitneyFilling.IsolatedDoublePointPacket.mate_swap,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.zero,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.source_sub,
    `Poincare4D.ActualSameGGlobalPushOff.SameGGlobalPushOffData.global_collision,
    `Poincare4D.ActualSameGGlobalPushOff.SameGGlobalPushOffData.source_pairs,
    `Poincare4D.ActualSameGGlobalPushOff.SameGGlobalPushOffData.source_count,
    `Poincare4D.ActualSameGGlobalPushOff.SameGGlobalPushOffData.physical_count,
    `Poincare4D.ActualSameGPushOffCells.SameGPushOffCellsData.left_offset_small,
    `Poincare4D.ActualSameGPushOffCells.SameGPushOffCellsData.right_offset_small,
    `Poincare4D.ActualSameGPushOffCells.SameGPushOffCellsData.left_opposite_small,
    `Poincare4D.ActualSameGPushOffCells.SameGPushOffCellsData.right_opposite_small,
    `Poincare4D.ActualSameGGlobalPushOff.sameGGlobalPushOffTarget_holds,
    `Poincare4D.ActualSameGGlobalPushOff.global_collision_from_room,
    `Poincare4D.ActualSameGGlobalPushOff.global_hits_eq_range,
    `Poincare4D.ActualSameGGlobalPushOff.indexed_sources_injective,
    `Poincare4D.ActualSameGGlobalPushOff.global_physical_eq_union,
    `Poincare4D.ActualSameGGlobalPushOff.global_source_count,
    `Poincare4D.ActualSameGPushOffAggregate.physical_index_injective_of_cells,
    `Poincare4D.ActualSameGPushOffAggregate.physical_union_count_of_cells,
    `Poincare4D.ActualSameGPushOffCells.sameGPushOffCellsTarget_holds,
    `Set.ncard_union_eq,
    `Set.InjOn.ncard_image,
    `Set.ncard_image_of_injective]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
