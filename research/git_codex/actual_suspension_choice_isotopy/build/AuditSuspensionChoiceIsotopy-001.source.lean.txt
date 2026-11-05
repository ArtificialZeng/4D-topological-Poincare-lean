import SuspensionChoiceIsotopyMain
import Lean

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualSuspensionChoiceIsotopy

theorem checked_partial_raw : partialSliceTarget := actual_suspension_partial_slice
 theorem checked_choice_raw : choiceIsotopyTarget := actual_suspension_choice_isotopy
 theorem checked_nonpositive_raw : choiceNonpositiveTarget := actual_suspension_choice_nonpositive

end Poincare4D.ActualSuspensionChoiceIsotopy

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SuspensionPartialSliceTarget,`SuspensionChoiceIsotopyTarget,
    `SuspensionPartialSliceCore,`SuspensionChoiceIsotopyCore,`SuspensionChoiceNonpositive,
    `SuspensionChoiceIsotopyMain,`AuditSuspensionChoiceIsotopy]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSuspensionChoiceIsotopy
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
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
    `Poincare4D.ActualSuspensionChoiceIsotopy.actual_suspension_partial_slice,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actual_suspension_choice_isotopy,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actual_suspension_choice_nonpositive]
  let targets : Array Name := #[
    `Poincare4D.ActualSuspensionChoiceIsotopy.partialSliceTarget,
    `Poincare4D.ActualSuspensionChoiceIsotopy.choiceIsotopyTarget,
    `Poincare4D.ActualSuspensionChoiceIsotopy.choiceNonpositiveTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualSuspensionChoiceIsotopy.actual_suspension_partial_slice_literal,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actual_suspension_choice_isotopy_literal,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actual_suspension_choice_nonpositive_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualSuspensionChoiceIsotopy.sliceBackward_forward,
    `Poincare4D.ActualSuspensionChoiceIsotopy.sliceForward_backward,
    `Poincare4D.ActualSuspensionChoiceIsotopy.sliceForward_continuous,
    `Poincare4D.ActualSuspensionChoiceIsotopy.sliceBackward_continuous,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualPartialSlice,
    `Poincare4D.ActualSuspensionChoiceIsotopy.sliceBackward_zero,
    `Poincare4D.ActualSuspensionChoiceIsotopy.sliceForward_zero,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualPartialSlice_zero_iff,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice_continuous,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice_inverse_continuous,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice_off_union,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice_zero_iff,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualZeroChoice,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualZeroChoice_inverse_continuous,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice_nonpositive_iff,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualNonpositiveChoice,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualNonpositiveChoice_inverse_continuous,
    `Poincare4D.ActualSuspensionZeroFinish.time_from_bounds,
    `Poincare4D.ActualSuspensionZeroFinish.active_of_zero,
    `Poincare4D.ActualSuspensionZeroFinish.time_from_active,
    `Poincare4D.ActualSuspensionZeroFinish.zero_from,
    `Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.dynamics,
    `Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.active_compact,
    `Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.level_rate_zero,
    `Poincare4D.NativeJointSuspension.GeneralSuspensionDynamics.time_backward,
    `Poincare4D.NativeJointSuspension.GeneralSuspensionDynamics.time_backward_bounds,
    `Poincare4D.NativeJointSuspension.GeneralSuspensionDynamics.active_iff,
    `Poincare4D.NativeJointSuspension.GeneralSuspensionDynamics.spatial_stationary_outside,
    `Poincare4D.NativeJointSuspension.GeneralSuspensionDynamics.add,
    `Poincare4D.NativeJointSuspension.GeneralSuspensionDynamics.continuous,
    `Poincare4D.NativeJointSuspension.GeneralSuspensionDynamics.ends,
    `Poincare4D.NativeSuspensionFlow.scalar_zero_of_band_derivative,
    `Homeomorph.subtype,
    `intermediate_value_univ]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  for n in seen do
    if n.toString.endsWith ".radial_suspension_endpoint" || n.toString.endsWith ".radialBandTarget_holds" then
      throwError "Special radial replacement entered generic actual comparison: {n}"
  liftIO <| IO.println "INTRINSIC_SAME_H_DISTINCT_EPS_REAL_PARTIAL_SPATIAL_HOMEOS_FULL_FLOW_INVERSE_JOINT_CONTINUITY_WHOLE_W_ZERO_NONPOSITIVE_CHOICE_HOMEOTOPY_COMPACT_UNION_BOTH_ENDS_IVT"
  liftIO <| IO.println "NO_DESIRED_FLOW_TIME_INVERSE_ZERO_SIGN_ISOTOPY_INPUT_NO_SPECIAL_T_RESELECTION_NO_ORIGINAL_MARKED_APPLICATION_FRAME_ROLE_ORIENTATION_WHITNEY_ZERO_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 3 LITERALS 3 STD3 {allowed}"
