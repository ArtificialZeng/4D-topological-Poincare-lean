import OriginalGlobalResidualMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalGlobalResidualLedger

theorem checked_witness_raw : originalGlobalResidualFromWitnessTarget := actual_original_global_residual_ledger_from_witness

theorem checked_original_raw : originalGlobalResidualPairTarget := actual_original_global_residual_ledger

end Poincare4D.ActualOriginalGlobalResidualLedger

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalGlobalResidualFamilyTarget,`OriginalGlobalResidualTarget,
    `OriginalGlobalResidualLiteral,`OriginalGlobalResidualFamily,`OriginalGlobalResidualNormalization,
    `OriginalGlobalResidualCore,`OriginalGlobalResidualMain,`AuditOriginalGlobalResidual]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalGlobalResidual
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
    `Poincare4D.ActualOriginalGlobalResidualLedger.actual_original_global_residual_ledger_from_witness,
    `Poincare4D.ActualOriginalGlobalResidualLedger.actual_original_global_residual_ledger,
    `Poincare4D.ActualOriginalGlobalResidualLedger.actual_original_global_residual_ledger_forget,
    `Poincare4D.ActualOriginalGlobalResidualLedger.actual_original_global_residual_ledger_pair_forget]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalGlobalResidualLedger.originalGlobalResidualFromWitnessTarget,
    `Poincare4D.ActualOriginalGlobalResidualLedger.originalGlobalResidualPairTarget,
    `Poincare4D.ActualOriginalGlobalResidualLedger.originalGlobalResidualForgetTarget,
    `Poincare4D.ActualOriginalGlobalResidualLedger.originalGlobalResidualPairForgetTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualOriginalGlobalResidualLedger.actual_original_global_residual_ledger_literal]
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
    `Poincare4D.ActualOriginalGlobalResidualLedger.originalGlobalResidualFromWitnessTarget_holds,
    `Poincare4D.ActualOriginalGlobalResidualLedger.originalGlobalResidualPairTarget_holds,
    `Poincare4D.ActualOriginalGlobalResidualLedger.originalGlobalResidualForgetTarget_holds,
    `Poincare4D.ActualOriginalGlobalResidualLedger.originalGlobalResidualPairForgetTarget_holds,
    `Poincare4D.ActualOriginalGlobalResidualLedger.normalizedRealizedWithGlobalResidualLedger_of_expanded,
    `Poincare4D.ActualOriginalGlobalResidualLedger.normalizedRealizedWithGlobalResidualLedger_forget,
    `Poincare4D.ActualOriginalGlobalResidualLedger.protectedGlobalResidualSphereFamily_of_expanded,
    `Poincare4D.ActualOriginalGlobalResidualLedger.protectedGlobalResidualSphereFamily_forget,
    `Poincare4D.ActualOriginalGlobalResidualLedger.selectedGlobalResidual_forget,
    `Poincare4D.ActualOriginalUnitPlaneNative.actual_original_unit_plane_native_with_ledger,
    `Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds,
    `Poincare4D.ActualMaskedResidualGlobalSigns.actual_masked_residual_global_signs,
    `Poincare4D.ActualNativeChartGlobalSignBridge.orientedSpherePlaneCoefficient,
    `Poincare4D.ActualNativeChartGlobalSignBridge.actualChartOrientationGauge,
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
  liftIO <| IO.println "ACTUAL_SAME_INCOMING_ORIENTATION_SUPPLIED_INTERNALLY_MU_BEFORE_ALL_PROFILES_SMALL_PARAMETER_BALL_NO_WHITNEY_ZERO_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 4 LITERALS 1 STD3 {allowed}"
