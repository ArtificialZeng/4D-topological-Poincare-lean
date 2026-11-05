import SuspensionFinalRegularityMain
import Lean

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualSuspensionFinalRegularity

theorem checked_generic_raw : suspensionFinalRegularityTarget := actual_suspension_final_regularity

theorem checked_normalized_raw : normalizedFinalRegularityTarget := actual_normalized_final_regularity

end Poincare4D.ActualSuspensionFinalRegularity

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SuspensionFinalRegularityTarget,`SuspensionFinalRegularityCore,
    `SuspensionFinalRegularityMain,`AuditSuspensionFinalRegularity]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSuspensionFinalRegularity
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
  let producers : Array Name := #[`Poincare4D.ActualSuspensionFinalRegularity.actual_suspension_final_regularity,
    `Poincare4D.ActualSuspensionFinalRegularity.actual_normalized_final_regularity]
  let targets : Array Name := #[`Poincare4D.ActualSuspensionFinalRegularity.suspensionFinalRegularityTarget,
    `Poincare4D.ActualSuspensionFinalRegularity.normalizedFinalRegularityTarget]
  let literals : Array Name := #[`Poincare4D.ActualSuspensionFinalRegularity.actual_suspension_final_regularity_literal,
    `Poincare4D.ActualSuspensionFinalRegularity.actual_normalized_final_regularity_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual final regularity producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen final regularity producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen final regularity raw"
    let some li := env.find? literals[i]! | throwError "Missing complete final regularity literal"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed complete final regularity literal"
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
    `Poincare4D.ActualSuspensionFinalRegularity.finalLevelRegularity,
    `Poincare4D.ActualSuspensionFinalRegularity.final_spatial_rate,
    `Poincare4D.ActualSuspensionFinalRegularity.productEnd_noncritical_of_rate,
    `Poincare4D.ActualSuspensionFinalRegularity.suspensionFinalRegularityTarget_holds,
    `Poincare4D.ActualSuspensionFinalRegularity.normalizedFinalRegularityTarget_holds,
    `Poincare4D.NativeFlow.exists_product_end_trace,
    `Poincare4D.ActualJointGlobalRegularFamily.normalizedFamily_one,
    `Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.normalized,
    `Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.positive,
    `Poincare4D.NativeComparisonTransport.SpatialFamilyField.rate,
    `Poincare4D.NativeComparisonTransport.SpatialFamilyField.tangent_ends,
    `Poincare4D.NativeComparisonTransport.SpatialFamilyField.smooth,
    `mfderiv_sub,`mfderiv_comp,`mfderiv_prod_left]
  for n in required do
    unless seen.contains n do throwError "Missing actual final-regularity supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "INTRINSIC_SAME_S_RATE_MINUS_ONE_REAL_END_TRACE_NATIVE_BOTTOM_TOP_NONCRITICAL_NORMALIZED_H1_INTERNAL"
  liftIO <| IO.println "GENERIC_AND_ORIGINAL_NORMALIZED_THREE_STRATA_ONLY_NO_BAND_TUBE_ORIENTATION_UNIT_WHITNEY_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
