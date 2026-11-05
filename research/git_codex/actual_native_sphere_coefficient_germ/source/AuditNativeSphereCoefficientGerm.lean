import NativeSphereCoefficientGermMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeSphereCoefficientGerm

theorem checked_raw : nativeSphereCoefficientGermTarget := actual_native_sphere_coefficient_germ

end Poincare4D.ActualNativeSphereCoefficientGerm

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeSphereCoefficientGermTarget,
    `NativeSphereCoefficientGermLiteral,
    `NativeSphereCoefficientGermCore,
    `NativeSphereCoefficientGermMain,
    `AuditNativeSphereCoefficientGerm]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeSphereCoefficientGerm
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
    `Poincare4D.ActualNativeSphereCoefficientGerm.actual_native_sphere_coefficient_germ]
  let targets : Array Name := #[
    `Poincare4D.ActualNativeSphereCoefficientGerm.nativeSphereCoefficientGermTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualNativeSphereCoefficientGerm.actual_native_sphere_coefficient_germ_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual native sphere coefficient germ producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact native sphere coefficient germ raw type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen native sphere coefficient germ target"
    let some li := env.find? literals[i]! | throwError "Missing full native sphere coefficient germ literal"
    unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do
      throwError "Changed full native sphere coefficient germ literal"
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
    `Poincare4D.ActualNativeSphereCoefficientGerm.nativeSphereCoefficientGermTarget_holds,
    `Filter.EventuallyEq.mfderiv_eq,
    `Filter.EventuallyEq.eq_of_nhds,
    `Poincare4D.ActualLocalPairTransversality.tangentTransport_apply_native,
    `Poincare4D.ActualNativeChartGlobalSignBridge.sphereNativeColumns,
    `Poincare4D.ActualNativeChartGlobalSignBridge.planeNativeColumns,
    `Poincare4D.ActualNativeChartGlobalSignBridge.orientedSpherePlaneCoefficient,
    `Poincare4D.ActualNativeOrientationNextSpec.nativeOrientationCorrection]
  for n in required do
    unless seen.contains n do throwError "Missing actual native sphere coefficient germ supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "NATIVE_MFDERIV_GERM_AND_BOTH_ACTUAL_PHYSICAL_TANGENT_TRANSPORTS"
  liftIO <| IO.println "SAME_POINT_SAME_GLOBAL_ORIENTATION_ANY_FRAME_NO_DIFFERENTIABILITY_OR_TRANSVERSALITY_INPUT"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
