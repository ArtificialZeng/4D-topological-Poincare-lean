import NativeSpherePunctureCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeSpherePunctureChart

theorem checked_native_sphere_puncture_raw : nativeSpherePunctureTarget :=
  actual_native_sphere_puncture

end Poincare4D.ActualNativeSpherePunctureChart

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeSpherePunctureTarget, `NativeSpherePunctureLiteral,
    `NativeSpherePunctureCore, `AuditNativeSpherePuncture]
  let ownedSet := owned.foldl (fun (seen : Std.HashSet Name) m => seen.insert m) {}
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeSpherePuncture
    if ownedSet.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count + 1
      if isPrivateName n then priv := priv + 1
      if n.isInternalDetail then gen := gen + 1
      modules := modules.insert m (modules.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"

  let producer := `Poincare4D.ActualNativeSpherePunctureChart.actual_native_sphere_puncture
  let raw := `Poincare4D.ActualNativeSpherePunctureChart.nativeSpherePunctureTarget
  let literal := `Poincare4D.ActualNativeSpherePunctureChart.nativeSpherePunctureLiteralTarget
  let contract := `Poincare4D.ActualNativeSpherePunctureChart.nativeSpherePuncture_exact
  let literalProducer := `Poincare4D.ActualNativeSpherePunctureChart.actual_native_sphere_puncture_literal
  let some (.thmInfo pi) := env.find? producer | throwError "Missing actual producer {producer}"
  let some (.defnInfo ri) := env.find? raw | throwError "Missing frozen raw {raw}"
  let some (.defnInfo li) := env.find? literal | throwError "Missing full literal {literal}"
  let some (.thmInfo bi) := env.find? contract | throwError "Missing compiled raw/literal contract {contract}"
  let some (.thmInfo lpi) := env.find? literalProducer | throwError "Missing literal producer {literalProducer}"
  unless pi.type == mkConst raw do throwError "Changed exact raw type {producer} {raw}"
  unless bi.type == mkApp2 (mkConst `Iff) (mkConst raw) (mkConst literal) do
    throwError "Changed compiled raw/literal contract {contract}"
  unless li.value.isForall && (← liftTermElabM <| Meta.isDefEq ri.value li.value) do
    throwError "Changed explicit full literal body {literal}"
  unless lpi.type == mkConst literal do throwError "Changed literal supplier type {literalProducer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"LITERAL {literalProducer} {literal}"
  liftIO <| IO.println s!"CONTRACT {contract} {raw} {literal}"

  let required : Array Name := #[
    `Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3_set_eq_sphere,
    `Poincare4D.ActualSmoothMorseNormalProducts.equalSetChartedSpace,
    `stereographic'_source, `stereographic'_target,
    `contMDiffOn_chart, `contMDiffOn_chart_symm,
    `Complex.orthonormalBasisOneI, `ContinuousLinearEquiv.toDiffeomorph,
    `PartialDiffeomorph.isLocalDiffeomorphAt,
    `IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv]
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:2] do
    -- Start from the native producer alone to test actual mathematical use.
    let mut stack := if phase == 0 then #[producer] else #[raw, literal, contract, literalProducer]
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
        if let some imp := Lean.Compiler.getImplementedBy? env n then
          unless inheritedCoreRuntime.contains n do
            throwError "Replaced mathematical closure {n} {imp}"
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
    if phase == 0 then
      for n in required do
        unless seen.contains n do throwError "Missing actual native puncture dependency {n}"
        let some i := env.getModuleIdxFor? n | throwError "Missing provider for actual supplier {n}"
        liftIO <| IO.println s!"USES {n}"
        liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
      liftIO <| IO.println s!"MAIN_CLOSURE {seen.size}"
  liftIO <| IO.println "ACTUAL_NATIVE_SPHERE_PUNCTURE_EXACT_POLE_WHOLE_COMPLEX_PLANE_SMOOTH_INVERSE_NATIVE_RANK"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
