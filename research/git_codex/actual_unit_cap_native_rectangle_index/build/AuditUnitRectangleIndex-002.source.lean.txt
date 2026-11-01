import UnitRectangleIndexConsumer
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapNativeRectangleIndexGate
theorem actual_chosen : ActualUnitCapNativeRectangleIndex.unitRectangleIndexChosenTarget :=
  ActualUnitCapNativeRectangleIndex.actual_unit_rectangle_native_index
theorem actual_family : ActualUnitCapNativeRectangleIndex.unitRectangleIndexFamilyTarget :=
  ActualUnitCapNativeRectangleIndex.actual_unit_rectangle_family_index
theorem actual_primitive : ActualUnitCapNativeRectangleIndex.unitRectangleIndexPrimitiveTarget :=
  ActualUnitCapNativeRectangleIndex.actual_unit_rectangle_primitive_index
end Poincare4D.ActualUnitCapNativeRectangleIndexGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitRectangleIndexTarget,`UnitRectangleTransitionCore,
    `UnitRectangleTransitionTopology,`UnitRectangleIndexCore,`UnitRectangleIndexFamilyCore,
    `UnitRectangleIndexMain,`UnitRectangleIndexConsumer,`AuditUnitRectangleIndex]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUnitRectangleIndex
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
    if modules.getD m 0==0 then throwError "Missing owned module {m}"
  let producers : Array Name := #[
    `Poincare4D.ActualUnitCapNativeRectangleIndex.actual_unit_rectangle_native_index,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.actual_unit_rectangle_family_index,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.actual_unit_rectangle_primitive_index]
  let targets : Array Name := #[
    `Poincare4D.ActualUnitCapNativeRectangleIndex.unitRectangleIndexChosenTarget,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.unitRectangleIndexFamilyTarget,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.unitRectangleIndexPrimitiveTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type==mkConst targets[i]! do throwError "Changed frozen raw type"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let literals : Array Name := #[
    `Poincare4D.ActualUnitCapNativeRectangleIndex.unit_rectangle_chosen_literal,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.unit_rectangle_common_family_literal]
  for i in [:literals.size] do
    let n := literals[i]!
    let some (.defnInfo td) := env.find? targets[i]! | throwError "Raw not definition"
    let some ci := env.find? n | throwError "Missing actual literal {n}"
    unless (← liftTermElabM <| Meta.isDefEq ci.type td.value) do throwError "Changed expanded literal {n}"
    liftIO <| IO.println s!"LITERAL {n} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualUnitCapNativeRectangleIndex.unitRectangleIndexChosenTarget_holds,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.unitRectangleIndexFamilyTarget_holds,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.unitRectangleIndexPrimitiveTarget_holds,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition_value,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition_native,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition_bottom,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.rectCorner_source,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition_joint,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition_operator_continuous,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition_inverse_joint,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition_det_continuous,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition_det_nonzero,
    `Poincare4D.ActualUnitCapCommonOrientation.common_full_trivialization_continuous,
    `Poincare4D.ActualUnitCapCommonOrientation.common_operator_of_joint,
    `Poincare4D.ActualUnitCapCommonOrientation.common_inverse_of_operator,
    `Poincare4D.ActualUnitCapCommonOrientation.unitTransition_value,
    `Poincare4D.ActualUnitCapCommonOrientation.bottom_left_source,
    `Poincare4D.ActualUnitCapCommonOrientation.actual_unit_common_orientation_family,
    `Poincare4D.ActualUnitCapCommonOrientation.unitTransition_left_common,
    `Poincare4D.ActualUnitCapCommonOrientation.UnitCommonOrientationData.common_sign,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.actual_chosen_unit_cap_rectangle_coordinates,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectQ_bottom_compat,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.UnitCapRectangleCoordinatesData.Q_bottom_compat,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectA_actual,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectQ_mk,
    `Poincare4D.ActualIntegerWholeBoundaryIndex.integerWholeBoundaryIndexTarget_holds,
    `Poincare4D.ActualIntegerWholeBoundaryIndex.actualModelBoundary_value,
    `Poincare4D.ActualIntegerWholeBoundaryIndex.actualModelBoundary_winding,
    `Poincare4D.ActualNativePatchBoundaryIndex.varyingLinearLoop,
    `Poincare4D.ActualNativePatchBoundaryIndex.varyingLinearLoop_winding,
    `Poincare4D.ActualNativePatchBoundaryIndex.rectangleTransitionHomotopy,
    `Poincare4D.ActualNativePatchBoundaryIndex.boundaryBase]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed actual supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {targets.size} LITERALS {literals.size} STD3 {allowed}"
