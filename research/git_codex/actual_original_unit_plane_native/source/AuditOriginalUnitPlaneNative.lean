import OriginalUnitPlaneNativeMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalUnitPlaneNative

theorem checked_witness_raw : originalUnitPlaneFromWitnessTarget := actual_original_unit_plane_native_from_witness

theorem checked_original_raw : originalUnitPlaneWithLedgerTarget := actual_original_unit_plane_native_with_ledger

end Poincare4D.ActualOriginalUnitPlaneNative

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalUnitPlaneNativeTarget,`OriginalUnitPlaneNativeLiteral,
    `OriginalUnitPlaneNativeSource,`OriginalUnitPlaneNativeTransport,
    `OriginalUnitPlaneNativeCore,`OriginalUnitPlaneNativeMain,`AuditOriginalUnitPlaneNative]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalUnitPlaneNative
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
    `Poincare4D.ActualOriginalUnitPlaneNative.actual_original_unit_plane_native_from_witness,
    `Poincare4D.ActualOriginalUnitPlaneNative.actual_original_unit_plane_native_with_ledger]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalUnitPlaneNative.originalUnitPlaneFromWitnessTarget,
    `Poincare4D.ActualOriginalUnitPlaneNative.originalUnitPlaneWithLedgerTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualOriginalUnitPlaneNative.actual_original_unit_plane_native_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual original unit producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact raw type"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let some (.defnInfo ti) := env.find? targets[1]! | throwError "Missing whole original raw"
  let some li := env.find? literals[0]! | throwError "Missing complete original literal"
  unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do
    throwError "Changed complete original literal"
  liftIO <| IO.println s!"LITERAL {literals[0]!} {targets[1]!}"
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
    `Poincare4D.ActualOriginalUnitPlaneNative.originalUnitPlaneFromWitnessTarget_holds,
    `Poincare4D.ActualOriginalUnitPlaneNative.originalUnitPlaneWithLedgerTarget_holds,
    `Poincare4D.ActualOriginalUnitPlaneNative.original_unit_source_mdiff,
    `Poincare4D.ActualOriginalUnitPlaneNative.original_unit_source_value,
    `Poincare4D.ActualOriginalUnitPlaneNative.native_mixed_surjective_of_reparametrized_sheet,
    `Poincare4D.ActualOriginalTwoCapUnitNative.actual_original_two_cap_unit_native,
    `Poincare4D.ActualOriginalExpandedSphereLedgerApplication.actual_original_expanded_sphere_ledger,
    `Poincare4D.ActualOriginalImmersionCapPair.OriginalImmersionWitness,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalSourceCollar_differentiable,
    `Poincare4D.ActualOriginalC3TransverseAssembly.diskChartedC3,
    `Poincare4D.ActualPhaseLiftCompression.same_point_tangent_transport,
    `Poincare4D.ActualPhaseLiftCompression.native_opposing_transverse_from_central,
    `mfderiv_comp_apply_of_eq]
  for n in required do
    unless seen.contains n do throwError "Missing actual native-unit supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  for n in #[`Poincare4D.ActualPhaseLiftCompression.actualTwoLiftCompressionTarget_holds,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftOpposingTransverseTarget_holds] do
    if seen.contains n then throwError "Unrelated new filling/profile producer entered actual proof {n}"
  liftIO <| IO.println "SAME_ORIGINAL_FULL_F_G_WITNESS_COMPLETE_EXPANDED_LEDGER_RETAINED_ACTUAL_PSI_COLLAR_DIFFERENTIAL_COMPLEX_SOURCE_TRANSPORT"
  liftIO <| IO.println "TRUE_MIXED_PRODUCT_DIFFERENCE_SURJECTIVITY_NO_SOURCE_INVERSE_PREMISE_NO_NEW_SUCCESS_INPUT_NOT_GLOBAL_SIGNS_WHITNEY_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 1 STD3 {allowed}"
