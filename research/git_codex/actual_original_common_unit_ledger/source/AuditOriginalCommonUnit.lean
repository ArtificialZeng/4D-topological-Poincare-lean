import OriginalCommonUnitMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCommonUnitLedger

theorem checked_witness_raw : originalCommonUnitFromWitnessTarget := actual_original_common_unit_ledger_from_witness

theorem checked_original_raw : originalCommonUnitPairTarget := actual_original_common_unit_ledger

end Poincare4D.ActualOriginalCommonUnitLedger

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalCommonUnitFamilyTarget,`OriginalCommonUnitTarget,
    `OriginalCommonUnitLiteral,`OriginalCommonUnitFamily,`OriginalCommonUnitNormalization,
    `OriginalCommonUnitCore,`OriginalCommonUnitMain,`AuditOriginalCommonUnit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalCommonUnit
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
    `Poincare4D.ActualOriginalCommonUnitLedger.actual_original_common_unit_ledger_from_witness,
    `Poincare4D.ActualOriginalCommonUnitLedger.actual_original_common_unit_ledger,
    `Poincare4D.ActualOriginalCommonUnitLedger.actual_original_common_unit_ledger_forget,
    `Poincare4D.ActualOriginalCommonUnitLedger.actual_original_common_unit_ledger_pair_forget]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalCommonUnitLedger.originalCommonUnitFromWitnessTarget,
    `Poincare4D.ActualOriginalCommonUnitLedger.originalCommonUnitPairTarget,
    `Poincare4D.ActualOriginalCommonUnitLedger.originalCommonUnitForgetTarget,
    `Poincare4D.ActualOriginalCommonUnitLedger.originalCommonUnitPairForgetTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualOriginalCommonUnitLedger.actual_original_common_unit_ledger_literal]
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
    `Poincare4D.ActualOriginalCommonUnitLedger.originalCommonUnitFromWitnessTarget_holds,
    `Poincare4D.ActualOriginalCommonUnitLedger.originalCommonUnitPairTarget_holds,
    `Poincare4D.ActualOriginalCommonUnitLedger.originalCommonUnitForgetTarget_holds,
    `Poincare4D.ActualOriginalCommonUnitLedger.originalCommonUnitPairForgetTarget_holds,
    `Poincare4D.ActualOriginalCommonUnitLedger.normalizedRealizedWithCommonUnitLedger_of_global,
    `Poincare4D.ActualOriginalCommonUnitLedger.normalizedRealizedWithCommonUnitLedger_forget,
    `Poincare4D.ActualOriginalCommonUnitLedger.protectedCommonUnitSphereFamily_of_global,
    `Poincare4D.ActualOriginalCommonUnitLedger.protectedCommonUnitSphereFamily_forget,
    `Poincare4D.ActualOriginalCommonUnitLedger.selectedCommonUnit_forget,
    `Poincare4D.ActualOriginalGlobalResidualLedger.actual_original_global_residual_ledger,
    `Poincare4D.ActualOriginalRetainedUnitCoefficient.actual_original_retained_unit_mixed,
    `Poincare4D.ActualNativeSpherePositiveFrame.actual_native_sphere_plane_coefficient_common_unit,
    `Poincare4D.ActualNativeSphereCoefficientGerm.actual_native_sphere_coefficient_germ,
    `Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds,
    `Poincare4D.ActualNativeChartGlobalSignBridge.orientedSpherePlaneCoefficient,
    `Poincare4D.ActualOriginalImmersionCapPair.OriginalImmersionWitness]
  for n in required do
    unless seen.contains n do throwError "Missing actual original residual-sign supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  for n in #[`Poincare4D.ActualPhaseLiftCompression.actualTwoLiftCompressionTarget_holds,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftOpposingTransverseTarget_holds] do
    if seen.contains n then throwError "Unrelated new filling/profile producer entered actual proof {n}"
  liftIO <| IO.println "SAME_ORIGINAL_F_G_FULL_WITNESS_OLD_READY_NORMALIZATION_CAP_MASK_E_PROFILE_Q_AND_UNIT_DATA_RETAINED"
  liftIO <| IO.println "SAME_ORIGINAL_ORIENTATION_MU_BEFORE_PROFILES_SIGMAUNIT_BEFORE_ALL_SMALL_PARAMETERS_AND_POSITIVE_FRAMES_NO_NEW_CENTER_SUCCESS_INPUT_NO_WHITNEY_ZERO_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 4 LITERALS 1 STD3 {allowed}"
