import UnitCommonOrientationConsumer
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapCommonOrientationGate
theorem actual_given : ActualUnitCapCommonOrientation.unitCommonOrientationGivenTarget :=
  ActualUnitCapCommonOrientation.actual_unit_common_orientation_given
theorem actual_primitive_family : ActualUnitCapCommonOrientation.unitCommonOrientationFamilyTarget :=
  ActualUnitCapCommonOrientation.actual_unit_common_orientation_family
end Poincare4D.ActualUnitCapCommonOrientationGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitCommonOrientationTarget,`UnitTransitionCore,`UnitTransitionJoint,`UnitLinearFamilyCore,`UnitTransitionContinuity,
    `UnitTransitionTrace,`UnitLeftAnchorCore,`UnitOrientationSignCore,
    `UnitCommonOrientationCore,`UnitCommonFamilyCore,`UnitCommonOrientationMain,
    `UnitCommonOrientationConsumer,`AuditUnitCommonOrientation]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUnitCommonOrientation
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
    `Poincare4D.ActualUnitCapCommonOrientation.actual_unit_common_orientation_given,
    `Poincare4D.ActualUnitCapCommonOrientation.actual_unit_common_orientation_family]
  let targets : Array Name := #[
    `Poincare4D.ActualUnitCapCommonOrientation.unitCommonOrientationGivenTarget,
    `Poincare4D.ActualUnitCapCommonOrientation.unitCommonOrientationFamilyTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type==mkConst targets[i]! do throwError "Changed frozen raw type"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let literals : Array Name := #[
    `Poincare4D.ActualUnitCapCommonOrientation.unit_common_orientation_given_literal]
  let some (.defnInfo td) := env.find? targets[0]! | throwError "Raw not definition"
  for n in literals do
    let some ci := env.find? n | throwError "Missing same-family literal {n}"
    unless (← liftTermElabM <| Meta.isDefEq ci.type td.value) do throwError "Changed expanded literal {n}"
    liftIO <| IO.println s!"LITERAL {n} {targets[0]!}"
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
    `Poincare4D.ActualUnitCapCommonOrientation.unitCommonOrientationGivenTarget_holds,
    `Poincare4D.ActualUnitCapCommonOrientation.unitCommonOrientationFamily_of_bottom,
    `Poincare4D.ActualUnitCapCommonOrientation.unitTransition,
    `Poincare4D.ActualUnitCapCommonOrientation.unitTransition_value,
    `Poincare4D.ActualUnitCapCommonOrientation.unitTransition_joint,
    `Poincare4D.ActualUnitCapCommonOrientation.common_operator_of_joint,
    `Poincare4D.ActualUnitCapCommonOrientation.common_inverse_of_operator,
    `Poincare4D.ActualUnitCapCommonOrientation.common_det_of_operator,
    `Poincare4D.ActualUnitCapCommonOrientation.common_det_nonzero,
    `Poincare4D.ActualUnitCapCommonOrientation.unitTransition_operator_continuous,
    `Poincare4D.ActualUnitCapCommonOrientation.unitTransition_inverse_joint,
    `Poincare4D.ActualUnitCapCommonOrientation.unitTransition_det_continuous,
    `Poincare4D.ActualUnitCapCommonOrientation.unitTransition_det_nonzero,
    `Poincare4D.ActualUnitCapCommonOrientation.unitTransition_native,
    `Poincare4D.ActualUnitCapCommonOrientation.unitTransition_boundary_trace,
    `Poincare4D.ActualUnitCapCommonOrientation.bottom_left_source,
    `Poincare4D.ActualUnitCapCommonOrientation.bottom_left_outside,
    `Poincare4D.ActualUnitCapCommonOrientation.genuine_transport_comp,
    `Poincare4D.ActualUnitCapCommonOrientation.oldLeftReading,
    `Poincare4D.ActualUnitCapCommonOrientation.oldLeftReading_congr,
    `Poincare4D.ActualUnitCapCommonOrientation.left_native_old,
    `Poincare4D.ActualUnitCapCommonOrientation.bottomDisk_common,
    `Poincare4D.ActualUnitCapCommonOrientation.bottomPoint_common,
    `Poincare4D.ActualUnitCapCommonOrientation.unitTransition_left_common,
    `Poincare4D.ActualUnitCapCommonOrientation.continuous_nonzero_positive_iff,
    `Poincare4D.ActualUnitCapCommonOrientation.orientation_const_of_actual_det,
    `Poincare4D.ActualUnitCapCommonOrientation.actual_sign_cases,
    `Poincare4D.ActualUnitUniformIntegerInsertion.actual_unit_uniform_insertion,
    `Poincare4D.ActualUnitUniformIntegerInsertion.unitUniformPhysicalTarget_holds,
    `Poincare4D.ActualUnitCapPrescribedSection.actual_chosen_unit_cap_prescribed_section,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actual_chosen_unit_cap_bottom_coordinates,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualA_actual,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ_mk,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ_prescribed_reading,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ_inverse_joint,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.actual_unit_cap_relative_normal_matching,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.UnitCapRelativeNormalMatchingData.unchanged_matching,
    `Poincare4D.ActualIntegerCommonOrientation.multiReading_anchor,
    `Poincare4D.ActualIntegerFrequencyQuotient.multiReading_surjective,
    `Poincare4D.ActualContinuousNormalDiskRounding.continuous_inverse_family]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed actual supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {targets.size} LITERALS {literals.size} STD3 {allowed}"
