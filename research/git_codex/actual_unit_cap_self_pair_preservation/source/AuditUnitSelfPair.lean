import UnitSelfPairMain
import AuditUnitSelfPairLocal
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitSelfPairGate
theorem actual_raw_0 : Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfModelZeroTarget :=
  Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_model_zero
theorem actual_raw_1 : Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfCollarRoomTarget :=
  Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_collar_room
theorem actual_raw_2 : Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfPairChosenTarget :=
  Poincare4D.ActualUnitCapSelfPairPreservation.actual_chosen_unit_cap_self_pairs
theorem actual_raw_3 : Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfGClearRepairTarget :=
  Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_g_clear_integer_repair
end Poincare4D.ActualUnitSelfPairGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitSelfPairCore,`UnitSelfRepair,`UnitSelfPairMain,`AuditUnitSelfPair]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditUnitSelfPair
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
  let old := `Poincare4D.ManifoldRelativeCompletion.mem_nativeInteriorChart_source
  let current := `Poincare4D.ActualNativeInteriorPair.nativeInteriorPoint
  let some oi := env.getModuleIdxFor? old | throwError "Missing exact existing completion chart"
  let some ni := env.getModuleIdxFor? current | throwError "Current native chart lost"
  unless env.header.moduleNames[oi.toNat]! == `CapPairingCompletionCharts do
    throwError "Unexpected completion chart provider"
  unless env.header.moduleNames[ni.toNat]! == `NativeInteriorCharts do
    throwError "Current native chart provider was replaced"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_model_zero,
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_model_zero_literal,
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_collar_room,
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_collar_room_literal,
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_chosen_unit_cap_self_pairs,
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_chosen_unit_cap_self_pairs_literal,
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_g_clear_integer_repair,
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_g_clear_integer_repair_literal]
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
    `Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfModelZeroTarget_holds,
    `Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfCollarRoomTarget_holds,
    `Poincare4D.ActualUnitCapSelfPairPreservation.SourceCollarIsolated,
    `Poincare4D.ActualUnitCapSelfPairPreservation.polar_second_constant_normal,
    `Poincare4D.ActualUnitCapSelfPairPreservation.footprint_disk_rectangle,
    `Poincare4D.ActualUnitCapSelfPairPreservation.changed_disk_rectangle,
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_rectangle_value,
    `Poincare4D.ActualUnitCapSelfPairPreservation.old_self_not_mem_room,
    `Poincare4D.ActualUnitCapSelfPairPreservation.old_self_germs,
    `Poincare4D.ActualUnitCapSelfPairPreservation.new_self_changed_false,
    `Poincare4D.ActualUnitCapSelfPairPreservation.new_self_old,
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_self_relation,
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_self_germs,
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_self_source_pairs,
    `Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfPairChosenTarget_holds,
    `Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfGClearRepairTarget_holds,
    `Poincare4D.ActualUnitGClearIntegerRepair.actual_unit_g_clear_integer_repair,
    `Poincare4D.ActualUnitCapGClearMixedTransfer.old_patch_mem,
    `Poincare4D.ActualUnitPolarTwistPatch.UnitPolarTwistData.patch_injective,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.source_disk_iff,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.rectangle_formula,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.source_formula,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.support_in,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.outside_germ,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.changed_in_U,
    `Poincare4D.ActualUnitBoundaryPolarRoom.PolarRoom.formula,
    `Poincare4D.ActualUnitBoundaryPolarRoom.PolarRoom.source_coordinates,
    `Filter.EventuallyEq.mfderiv_eq]
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_model_zero,
     `Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfModelZeroTarget),
    (`Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_collar_room,
     `Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfCollarRoomTarget),
    (`Poincare4D.ActualUnitCapSelfPairPreservation.actual_chosen_unit_cap_self_pairs,
     `Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfPairChosenTarget),
    (`Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_g_clear_integer_repair,
     `Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfGClearRepairTarget)]
  for (producer,target) in pairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed frozen exact target type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  for (producer,target) in pairs do
    let literal := producer.appendAfter "_literal"
    let some expanded := env.find? literal | throwError "Missing literal original contract"
    unless (← liftTermElabM <| Meta.isDefEq expanded.type (mkConst target)) do
      throwError "Expanded original SAME-data contract differs from frozen raw"
    liftIO <| IO.println s!"LITERAL {literal} {target}"
  liftIO <| IO.println "EXACT_FOUR_SELF_RAW_FOUR_LITERAL_TRUE_ISOLATION_SAME_R_F_ALL_M"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
