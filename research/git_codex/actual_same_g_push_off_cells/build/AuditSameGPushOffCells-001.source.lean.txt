import SameGPushOffMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGPushOffCellsGate
open ActualSameGPushOffCells
theorem actual_cells : sameGPushOffCellsTarget := sameGPushOffCellsTarget_holds
end Poincare4D.ActualSameGPushOffCellsGate
#print axioms Poincare4D.ActualSameGPushOffCellsGate.actual_cells

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SameGPushOffCellsTarget, `SameGPushOffRadius, `SameGPushOffGeometry, `SameGPushOffCore, `SameGPushOffMain, `AuditSameGPushOffCells]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSameGPushOffCells
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected wholesale NativeInterior alias imported"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualSameGPushOffCells.sameGPushOffCellsTarget_holds]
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
    `Poincare4D.ActualSameGPushOffCells.actual_push_off_radii,
    `Poincare4D.ActualSameGPushOffCells.actual_left_formula,
    `Poincare4D.ActualSameGPushOffCells.actual_right_formula,
    `Poincare4D.ActualSameGPushOffCells.actual_left_source_interior,
    `Poincare4D.ActualSameGPushOffCells.actual_right_source_interior,
    `Poincare4D.ActualSameGPushOffCells.actual_whole_source_feet,
    `Poincare4D.ActualSameGPushOffCells.actual_left_collision,
    `Poincare4D.ActualSameGPushOffCells.actual_right_collision,
    `Poincare4D.ActualSameGPushOffCells.actual_left_point,
    `Poincare4D.ActualSameGPushOffCells.actual_right_point,
    `Poincare4D.ActualSameGPushOffCells.actual_left_hits,
    `Poincare4D.ActualSameGPushOffCells.actual_right_hits,
    `Poincare4D.ActualSameGPushOffCells.actual_physical_distinct,
    `Poincare4D.ActualSameGPushOffCells.actual_cross_disjoint,
    `Poincare4D.ActualFinitePlumbingRooms.finite_common_positive_radius,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.left_matches,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.right_matches,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.source_interior,
    `Poincare4D.ActualFinitePlumbingRooms.FinitePlumbingRooms.same_chart,
    `Poincare4D.ActualFinitePlumbingRooms.FinitePlumbingRooms.same_radius,
    `Poincare4D.ActualFinitePlumbingRooms.FinitePlumbingRooms.preimage_exact,
    `Poincare4D.ActualFinitePlumbingRooms.FinitePlumbingRooms.room_pairwise,
    `Poincare4D.OriginalRawGenericWhitneyFilling.IsolatedDoublePointPacket.source_left_axis,
    `Poincare4D.OriginalRawGenericWhitneyFilling.IsolatedDoublePointPacket.source_right_axis,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.delta_room,
    `Poincare4D.ActualDoublePointPlumbing.LocalPlumbing.closed_target]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let p := `Poincare4D.ActualSameGPushOffCells.sameGPushOffCellsTarget_holds
  let t := `Poincare4D.ActualSameGPushOffCells.sameGPushOffCellsTarget
  let some ci := env.find? p | throwError "Missing actual producer"
  unless ci.type == mkConst t do throwError "Changed exact frozen raw type"
  liftIO <| IO.println s!"SUPPLIED {p} {t}"

  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
