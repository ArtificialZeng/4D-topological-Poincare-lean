import SameGGlobalPushOffMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGGlobalPushOffGate
theorem actual_global_push_off_target : ActualSameGGlobalPushOff.sameGGlobalPushOffTarget :=
  ActualSameGGlobalPushOff.sameGGlobalPushOffTarget_holds
end Poincare4D.ActualSameGGlobalPushOffGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SameGGlobalPushOffTarget, `SameGGlobalPushOffAlgebra, `SameGGlobalPushOffCore, `SameGGlobalPushOffMain, `AuditSameGGlobalPushOff]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSameGGlobalPushOff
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

  let producers : Array Name := #[`Poincare4D.ActualSameGGlobalPushOff.sameGGlobalPushOffTarget_holds]
  let targets : Array Name := #[`Poincare4D.ActualSameGGlobalPushOff.sameGGlobalPushOffTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed frozen raw"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let old := `Poincare4D.ManifoldRelativeCompletion.mem_nativeInteriorChart_source
  let current := `Poincare4D.ActualNativeInteriorPair.nativeInteriorPoint
  let some oi := env.getModuleIdxFor? old | throwError "Missing exact existing completion chart"
  let some ni := env.getModuleIdxFor? current | throwError "Current native chart lost"
  unless env.header.moduleNames[oi.toNat]! == `CapPairingCompletionCharts do
    throwError "Unexpected restored completion chart provider"
  unless env.header.moduleNames[ni.toNat]! == `NativeInteriorCharts do
    throwError "Current native chart provider was replaced"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected wholesale chart alias"
  liftIO <| IO.println "EXACT_EXISTING_COMPLETION_CHART_ADDITION_CURRENT_NATIVE_CHART_PRESERVED"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualSameGGlobalPushOff.step_push_to_zero,
    `Poincare4D.ActualSameGGlobalPushOff.step_zero_to_push,
    `Poincare4D.ActualSameGGlobalPushOff.global_collision_from_room,
    `Poincare4D.ActualSameGGlobalPushOff.indexed_sources_mem,
    `Poincare4D.ActualSameGGlobalPushOff.indexed_physical,
    `Poincare4D.ActualSameGGlobalPushOff.indexed_sources_injective,
    `Poincare4D.ActualSameGGlobalPushOff.global_hits_eq_range,
    `Poincare4D.ActualSameGGlobalPushOff.global_physical_eq_union,
    `Poincare4D.ActualSameGGlobalPushOff.global_source_finite,
    `Poincare4D.ActualSameGGlobalPushOff.global_source_count,
    `Poincare4D.ActualPlumbingCollisionClassification.actualPlumbingCollisionTarget_holds,
    `Poincare4D.ActualSameGPushOffCells.sameGPushOffCellsTarget_holds,
    `Poincare4D.ActualSameGPushOffAggregate.physical_index_injective_of_cells,
    `Poincare4D.ActualSameGPushOffAggregate.physical_index_range,
    `Poincare4D.ActualSameGPushOffAggregate.physical_union_finite,
    `Poincare4D.ActualSameGPushOffAggregate.physical_union_count_of_cells]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_ENTIRE_SOURCE_COLLISIONS_AND_TWO_PER_REPRESENTATIVE_TRUE_COUNT_NO_PRESCRIBED_EULER_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
