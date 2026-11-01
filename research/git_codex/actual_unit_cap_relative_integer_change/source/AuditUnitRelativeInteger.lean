import UnitRelativeIntegerConsumer
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapRelativeIntegerChangeGate
theorem actual_family : ActualUnitCapRelativeIntegerChange.unitRelativeIntegerFamilyTarget :=
  ActualUnitCapRelativeIntegerChange.actual_unit_relative_integer_family
theorem actual_repair : ActualUnitCapRelativeIntegerChange.unitPrescribedSectionRepairTarget :=
  ActualUnitCapRelativeIntegerChange.actual_unit_prescribed_section_repair
end Poincare4D.ActualUnitCapRelativeIntegerChangeGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitRelativeIntegerTarget,`UnitRelativeFrontier,
    `UnitRelativeDenominator,`UnitRelativeWinding,`UnitRelativeFamilyCore,
    `UnitRelativeIntegerMain,`UnitRelativeIntegerConsumer,`AuditUnitRelativeInteger]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUnitRelativeInteger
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
    `Poincare4D.ActualUnitCapRelativeIntegerChange.actual_unit_relative_integer_family,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.actual_unit_prescribed_section_repair]
  let targets : Array Name := #[
    `Poincare4D.ActualUnitCapRelativeIntegerChange.unitRelativeIntegerFamilyTarget,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.unitPrescribedSectionRepairTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type==mkConst targets[i]! do throwError "Changed frozen raw type"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let literals : Array Name := #[
    `Poincare4D.ActualUnitCapRelativeIntegerChange.actual_unit_relative_integer_family_literal,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.actual_unit_prescribed_section_repair_literal]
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
    `Poincare4D.ActualUnitCapRelativeIntegerChange.unitRelativeIntegerFamilyTarget_holds,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.unitPrescribedSectionRepairTarget_holds,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.actual_family_winding,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.actual_family_integer_change,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.actual_relative_winding,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.actual_rectangle_ratio_loop,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.scalarFront,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.scalarRho_bottom,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.scalarRho_sides,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.rectangle_value_winding_zero,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.rectangleValueHomotopy,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.integerLoopData_value,
    `Poincare4D.ActualUnitCapCommonOrientation.actual_unit_common_orientation_family,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.actual_unit_rectangle_family_index,
    `Poincare4D.ActualUnitCapNativeRectangleIndex.UnitRectangleFamilyIndexData.winding_common,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.actual_chosen_unit_rectangle_ratio,
    `Poincare4D.ActualUnitCircleRatioExcision.actual_unit_circle_ratio_excision,
    `Poincare4D.ActualUnitCapCircleRatioTrace.actual_unit_circle_ratio,
    `Poincare4D.ActualUnitCircleAngularClock.actual_unit_circle_angular_clock,
    `Poincare4D.ActualLoopRatioWinding.loopRatioWindingTarget_holds,
    `Poincare4D.ActualIntegerFramingObstruction.realArgument_independent,
    `Poincare4D.ActualIntegerFramingObstruction.realArgument_endpoint,
    `Poincare4D.ActualIntegerFramingObstruction.ActualIntegerFramingData.extension_iff,
    `Poincare4D.ActualUnitCapCommonOrientation.UnitCommonOrientationData.sign_cases]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed actual supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {targets.size} LITERALS {literals.size} STD3 {allowed}"
