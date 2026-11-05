import ModelZeroCocoreAxisMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualModelZeroCocoreAxis
theorem checked_original_raw : modelZeroCocoreAxisTarget := actual_model_zero_cocore_axis
end Poincare4D.ActualModelZeroCocoreAxis

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ModelZeroCocoreAxisTarget,`ModelZeroCocoreAxisGeometry,
    `ModelZeroCocoreAxisCore,`ModelZeroCocoreAxisMain,`AuditModelZeroCocoreAxis]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditModelZeroCocoreAxis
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
    `Poincare4D.ActualModelZeroCocoreAxis.actual_model_zero_cocore_axis]
  let targets : Array Name := #[
    `Poincare4D.ActualModelZeroCocoreAxis.modelZeroCocoreAxisTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualModelZeroCocoreAxis.actual_model_zero_cocore_axis_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    let literalType ← liftTermElabM <| Meta.whnf ti.value
    unless (←liftTermElabM <| Meta.isDefEq li.type literalType) do throwError "Changed expanded literal"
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
    `Poincare4D.ActualModelZeroCocoreAxis.continuous_axisRadius,
    `Poincare4D.ActualModelZeroCocoreAxis.actual_radius_sq,
    `Poincare4D.ActualModelZeroCocoreAxis.actual_axis_radius_bounds,
    `Poincare4D.ActualModelZeroCocoreAxis.actual_axis_radius_square,
    `Poincare4D.ActualModelZeroCocoreAxis.continuous_positiveDirection,
    `Poincare4D.ActualModelZeroCocoreAxis.positiveDirection_norm,
    `Poincare4D.ActualModelZeroCocoreAxis.continuous_axisModelPoint,
    `Poincare4D.ActualModelZeroCocoreAxis.axisModelPoint_original_source,
    `Poincare4D.ActualModelZeroCocoreAxis.modelZeroCocoreCurve,
    `Poincare4D.ActualModelZeroCocoreAxis.modelZeroCocoreCurve_zero,
    `Poincare4D.ActualModelZeroCocoreAxis.modelZeroCocoreAxisProperty_holds,
    `Poincare4D.ActualFreeFaceLevelIsotopy.normalizedFamily_chart_formula,
    `Poincare4D.ActualInitialCocoreAxis.actual_initial_cocore_axis,
    `Poincare4D.ActualInitialCocoreAxis.smoothCap_axis,
    `Poincare4D.ActualJointGlobalRegularFamily.normalizedFamily_one,
    `DifferentialGeometry.Topology.Morse.CellAttachment.modelRoundedFunction_eq_attached_of_norm_le]
  for n in required do
    unless seen.contains n do throwError "Missing genuine supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let forbidden : Array Name := #[
    `Poincare4D.ActualFreeFaceLevelIsotopy.radial_suspension_endpoint,
    `Poincare4D.ActualFreeFaceLevelIsotopy.radialSuspensionTarget_holds]
  for n in forbidden do
    if seen.contains n then throwError "Unexpected special suspension rechoice in actual closure {n}"
  let intrinsicSpecs : Array (Name × Array String) := #[
    (`Poincare4D.ActualModelZeroCocoreAxis.modelZeroCocoreAxisTarget,#["modelZeroCocoreAxisProperty"]),
    (`Poincare4D.ActualModelZeroCocoreAxis.modelZeroCocoreAxisProperty,
      #["selectedCellParameters","closedPositiveSphere","selectedPoint","controlledAllStrataPastingHomeomorph",
        "unionHomeomorph","recombine","sqrt","normalizedFamily"])]
  for (n,ss) in intrinsicSpecs do
    let some (.defnInfo d) := env.find? n | throwError "Missing intrinsic definition {n}"
    let names := d.value.getUsedConstants
    for suffix in ss do
      unless names.any (fun k => k.toString.endsWith ("." ++ suffix)) do
        throwError "Wrong intrinsic construction {n}: missing {suffix}"
  liftIO <| IO.println "INTRINSIC_TRUE_CONTINUOUS_SAME_ANGLE_SAME_ORIGINAL_CHART_ALL_TIME_H_ZERO_ACTUAL_OLD_CONTROLLED_PA_START_SMALL_POSITIVE_SPHERE_END_ORIGINAL_G_VALUE"
  liftIO <| IO.println "NO_ZERO_CURVE_OR_CHART_SUCCESS_INPUT_NO_SPECIAL_S_RADIAL_FIELD_A_RECHOICE_NATIVE_TUBE_FRAME_WHITNEY_ZERO_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
