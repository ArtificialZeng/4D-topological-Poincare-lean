import NativeCoherentFixedGenMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeCoherentFixedGen

theorem checked_frozen_point_raw : nativeCoherentFixedGenTarget := actual_native_coherent_fixed_gen

theorem checked_frozen_sum_raw : nativeCoherentFixedGenColumnSumTarget :=
  actual_native_coherent_fixed_gen_column_sum

end Poincare4D.ActualNativeCoherentFixedGen

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeCoherentFixedGenColumnSumCore,`NativeCoherentFixedGenCore,`NativeCoherentFixedGenMain,`NativeCoherentFixedGenTarget,`NativePrimitiveCalibration,`AuditNativeCoherentFixedGen]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeCoherentFixedGen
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
  let producers : Array Name := #[`Poincare4D.ActualNativeCoherentFixedGen.actual_native_coherent_fixed_gen,
    `Poincare4D.ActualNativeCoherentFixedGen.actual_native_coherent_fixed_gen_column_sum]
  let targets : Array Name := #[`Poincare4D.ActualNativeCoherentFixedGen.nativeCoherentFixedGenTarget,
    `Poincare4D.ActualNativeCoherentFixedGen.nativeCoherentFixedGenColumnSumTarget]
  let literals : Array Name := #[`Poincare4D.ActualNativeCoherentFixedGen.actual_native_coherent_fixed_gen_literal,
    `Poincare4D.ActualNativeCoherentFixedGen.actual_native_coherent_fixed_gen_column_sum_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual fixed-GEN producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen fixed-GEN raw"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing entire output-body literal"
    unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed entire literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let forgets : Array Name := #[`Poincare4D.ActualNativeCoherentFixedGen.native_fixed_gen_forget_column_sum,
    `Poincare4D.ActualNativeCoherentFixedGen.native_fixed_gen_sum_forget_point,`Poincare4D.ActualNativeCoherentFixedGen.native_fixed_gen_sum_forget_column_sum]
  let fsrc : Array Name := #[targets[0]!,targets[1]!,targets[1]!]
  let fdst : Array Name := #[`Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyColumnSumTarget,targets[0]!,
    `Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyColumnSumTarget]
  for i in [:forgets.size] do
    let some ci := env.find? forgets[i]! | throwError "Missing complete forget consumer"
    let expected : Expr := .forallE .anonymous (mkConst fsrc[i]!) (mkConst fdst[i]!) .default
    unless (← liftTermElabM <| Meta.isDefEq ci.type expected) do
      throwError "Changed entire old-target forget type"
    liftIO <| IO.println s!"FORGET {forgets[i]!} {fsrc[i]!} {fdst[i]!}"
  let roots := producers ++ literals ++ forgets
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if let some imp := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {n} {imp}"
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
    `Poincare4D.ActualNativeCoherentFixedGen.primitive_generators_calibration,
    `Poincare4D.ActualNativeCoherentFixedGen.relative_target_canonical_primitive,
    `Poincare4D.ActualNativeCoherentFixedGen.actual_row_calibration,
    `Poincare4D.ActualNativeCoherentFixedGen.nativeCoherentFixedGenTarget_holds,
    `Poincare4D.ActualNativeCoherentFixedGen.nativeCoherentFixedGenColumnSumTarget_holds,
    `Poincare4D.ActualNativeCoherentFixedGen.native_fixed_gen_forget_column_sum,
    `Poincare4D.ActualNativeCoherentFixedGen.native_fixed_gen_sum_forget_point,
    `Poincare4D.ActualNativeCoherentFixedGen.native_fixed_gen_sum_forget_column_sum,
    `Poincare4D.ActualNativeCoherentFamilyIntegral.actual_native_coherent_family_column_sum,
    `Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyColumnSumTarget_holds,
    `Poincare4D.ActualNativeCoherentFamilyIntegral.actual_native_coherent_family_integral,
    `Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyIntegralTarget_holds,
    `Poincare4D.ActualNativeTubeRoleReadCoefficient.target_canonical_sphere_primitive,
    `Poincare4D.ActualNativeTubeRoleReadCoefficient.targetCanonicalSphereClass,
    `Poincare4D.ActualNativeTubeRoleReadCoefficient.tube_read_target_full_value,
    `Poincare4D.ActualAllStrataLocalTwoPair.targetGenerator,
    `Poincare4D.ActualAllStrataLocalTwoPair.targetGenerator_primitive,
    `Poincare4D.ActualOriginalTwoCoreRelativeRead.targetPoint_contractible,
    `Poincare4D.ActualOriginalTwoCoreRelativeRead.targetSphereHomeomorph,
    `DifferentialGeometry.Topology.integralAbsoluteToRelativeIsoOfContractible,
    `Int.eq_one_or_neg_one_of_mul_eq_one]
  for n in required do
    unless seen.contains n do throwError "Missing actual cell-pair supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ENTIRE_OLD_COHERENT_COLUMN_SUM_SAME_OLD_ROW_COLUMN_UNITS_SEPARATE_ROW_CALIBRATION_AFTER_ANY_FIXED_TARGET_BEFORE_ALL_COLUMNS_NORMALS_FINSUPP"
  liftIO <| IO.println "EXACT_EXISTING_FIXED_TARGET_GENERATOR_TWO_REAL_PRIMITIVES_TRUE_RELATIVE_VALUES_AND_FULL_SUM_NO_PHYSICAL_ORIGINAL_TUBE_FAMILY_ZERO_UNIT_FRAME_DET_CASSON_CANCELLATION_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 FORGETS 3 STD3 {allowed}"
