import OriginalTwoCapUnitNativeMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalTwoCapUnitNative

theorem checked_selected_raw : selectedTwoCapUnitNativeTarget := actual_selected_two_cap_unit_native

theorem checked_original_raw : originalTwoCapUnitNativeFromWitnessTarget := actual_original_two_cap_unit_native

end Poincare4D.ActualOriginalTwoCapUnitNative

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalTwoCapUnitNativeTarget,`OriginalTwoCapUnitNativeLiteral,
    `OriginalTwoCapUnitNativeCore,`OriginalTwoCapUnitNativeMain,`AuditOriginalTwoCapUnitNative]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalTwoCapUnitNative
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
    `Poincare4D.ActualOriginalTwoCapUnitNative.actual_selected_two_cap_unit_native,
    `Poincare4D.ActualOriginalTwoCapUnitNative.actual_original_two_cap_unit_native]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalTwoCapUnitNative.selectedTwoCapUnitNativeTarget,
    `Poincare4D.ActualOriginalTwoCapUnitNative.originalTwoCapUnitNativeFromWitnessTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualOriginalTwoCapUnitNative.actual_selected_two_cap_unit_native_literal,
    `Poincare4D.ActualOriginalTwoCapUnitNative.actual_original_two_cap_unit_native_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual native-unit producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact native-unit raw type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen native-unit target"
    let some li := env.find? literals[i]! | throwError "Missing full native-unit literal"
    unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do
      throwError "Changed full native-unit literal"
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
    `Poincare4D.ActualOriginalTwoCapUnitNative.selected_sphere_geometry,
    `Poincare4D.ActualOriginalTwoCapUnitNative.selectedTwoCapUnitNativeTarget_holds,
    `Poincare4D.ActualOriginalTwoCapUnitNative.originalTwoCapUnitNativeFromWitnessTarget_holds,
    `Poincare4D.ActualOriginalImmersionCapPair.OriginalImmersionWitness,
    `Poincare4D.ActualSelectedTwoCapNoncapLedger.actual_selected_two_cap_noncap_ledger,
    `Poincare4D.ActualTwoCapCompressionSphere.actual_fixed_profile_cap_rank,
    `Poincare4D.ActualTwoCapCompressionSphere.two_cap_sphere_smooth,
    `Poincare4D.ActualTwoCapCompressionSphere.two_cap_sphere_rank,
    `Poincare4D.ActualTwoCapCompressionSphere.two_cap_middle_eq,
    `Poincare4D.ActualPhaseLiftCompression.native_opposing_transverse_from_central,
    `Poincare4D.ActualPhaseLiftCompression.transverse_kernel_replacement,
    `Poincare4D.ActualImmersedOpposingCapPreparation.betaPt_eq_neg_crossing,
    `Poincare4D.ActualOriginalC3TransverseAssembly.diskChartedC3,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus]
  for n in required do
    unless seen.contains n do throwError "Missing actual native-unit supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  for n in #[`Poincare4D.ActualPhaseLiftCompression.actualTwoLiftCompressionTarget_holds,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftOpposingTransverseTarget_holds] do
    if seen.contains n then throwError "Unrelated new filling/profile producer entered actual proof {n}"
  liftIO <| IO.println "SAME_ORIGINAL_FULL_F_G_WITNESS_ACTUAL_PSI_ENDPOINT_NATIVE_TORUS_BETA_CONVERSION_EXPANDED_SOURCE_SAME_FIXED_PROFILE_ALL_CAPS_ACTUAL_SPHERE_G_NATIVE_UNIT"
  liftIO <| IO.println "REAL_NONCAP_LEDGER_TRUE_NATIVE_KERNEL_TRANSPORT_NOT_RADIAL_CONCLUSION_NOT_SMALL_C_SOURCE_NEW_FILLING_PROFILES_SIGNS_WHITNEY_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
