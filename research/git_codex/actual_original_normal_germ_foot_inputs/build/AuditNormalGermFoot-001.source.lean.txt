import NormalGermFootConsumer
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalNormalGermFootInputsGate
theorem supplied_actual_raw : ActualOriginalNormalGermFootInputs.normalGermFootInputsTarget :=
  ActualOriginalNormalGermFootInputs.normalGermFootInputsTarget_holds
end Poincare4D.ActualOriginalNormalGermFootInputsGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NormalGermFootTarget,`NormalGermFootCore,
    `NormalGermFootMain,`NormalGermFootConsumer,`AuditNormalGermFoot]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNormalGermFoot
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
  let producer := `Poincare4D.ActualOriginalNormalGermFootInputs.normalGermFootInputsTarget_holds
  let target := `Poincare4D.ActualOriginalNormalGermFootInputs.normalGermFootInputsTarget
  let some ci := env.find? producer | throwError "Missing producer"
  unless ci.type == mkConst target do throwError "Changed frozen primitive raw"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[producer,
    `Poincare4D.ActualOriginalNormalGermFootInputs.expanded_original_normal_germ_foot_consumer]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      let values : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in values.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualOriginalNormalGermFootInputs.normalGerm,
    `Poincare4D.ActualOriginalNormalGermFootInputs.germAnnulus,
    `Poincare4D.ActualOriginalNormalGermFootInputs.wholeSourceFeet,
    `Poincare4D.ActualOriginalNormalGermFootInputs.normalGerm_smooth,
    `Poincare4D.ActualOriginalNormalGermFootInputs.normalGerm_ne_zero,
    `Poincare4D.ActualOriginalNormalGermFootInputs.normalGerm_circle,
    `Poincare4D.ActualOriginalNormalGermFootInputs.wholeSourceFeet_compact,
    `Poincare4D.ActualOriginalNormalGermFootInputs.wholeSourceFeet_interior,
    `Poincare4D.ActualOriginalNormalGermFootInputs.wholeSourceFeet_disjoint_circle,
    `Poincare4D.ActualSameGAnnularJetRoom.actual_xi_smooth,
    `Poincare4D.ActualSameGAnnularJetRoom.actual_xi_native_invertible,
    `Poincare4D.ActualAnnularNormalJetIsotopy.normal_invertible,
    `Poincare4D.ActualSameGNormalInverseComparison.actual_normal_reading,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.source_interior,
    `Poincare4D.OriginalRawGenericWhitneyFilling.IsolatedDoublePointPacket.representatives_finite,
    `ContDiffOn.fderiv_of_isOpen,`ContDiffOn.clm_apply,`isCompact_iUnion]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_DERIVATIVE_VECTOR_GERM_INFINITY_SMOOTH_NONZERO_READING_WHOLE_ORIGINAL_GDELTA_FEET_COMPACT_INTERIOR_CIRCLE_DISJOINT_EMPTY_ALLOWED"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 STD3 {allowed}"
