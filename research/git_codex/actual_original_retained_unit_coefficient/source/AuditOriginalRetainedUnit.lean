import OriginalRetainedUnitMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalRetainedUnitCoefficient

theorem checked_mixed_raw : originalRetainedUnitMixedTarget :=
  actual_original_retained_unit_mixed

theorem checked_coefficient_raw : originalRetainedUnitCoefficientTarget :=
  actual_original_retained_unit_coefficient

end Poincare4D.ActualOriginalRetainedUnitCoefficient

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalRetainedUnitTarget,`OriginalRetainedUnitLiteral,
    `OriginalRetainedUnitCore,`OriginalRetainedUnitMain,`AuditOriginalRetainedUnit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalRetainedUnit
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
    `Poincare4D.ActualOriginalRetainedUnitCoefficient.actual_original_retained_unit_mixed,
    `Poincare4D.ActualOriginalRetainedUnitCoefficient.actual_original_retained_unit_coefficient]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalRetainedUnitCoefficient.originalRetainedUnitMixedTarget,
    `Poincare4D.ActualOriginalRetainedUnitCoefficient.originalRetainedUnitCoefficientTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualOriginalRetainedUnitCoefficient.actual_original_retained_unit_mixed_literal,
    `Poincare4D.ActualOriginalRetainedUnitCoefficient.actual_original_retained_unit_coefficient_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual retained-unit producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact retained-unit raw type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen retained-unit raw"
    let some li := env.find? literals[i]! | throwError "Missing complete retained-unit literal"
    unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do
      throwError "Changed complete retained-unit literal"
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
    `Poincare4D.ActualOriginalRetainedUnitCoefficient.originalRetainedUnitMixedTarget_holds,
    `Poincare4D.ActualOriginalRetainedUnitCoefficient.originalRetainedUnitCoefficientTarget_holds,
    `Poincare4D.ActualOriginalUnitPlaneNative.original_unit_source_mdiff,
    `Poincare4D.ActualOriginalUnitPlaneNative.original_unit_source_value,
    `Poincare4D.ActualOriginalUnitPlaneNative.native_mixed_surjective_of_reparametrized_sheet,
    `Poincare4D.ActualPhaseLiftCompression.native_opposing_transverse_from_central,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus,
    `Poincare4D.ActualNativeSpherePlaneCoefficientUnit.actual_native_sphere_plane_coefficient_unit]
  for n in required do
    unless seen.contains n do throwError "Missing actual native-unit supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "SAME_RETAINED_ORIGINAL_WITNESS_UNIT_PSI_S_P_HIT_DIRECT_CENTRAL_TRANSVERSE_AND_ACTUAL_SOURCE_TRANSPORT"
  liftIO <| IO.println "TRUE_NATIVE_MIXED_AND_ORIENTED_COEFFICIENT_UNIT_AT_GIVEN_POINT_NO_NEW_SELECTED_WIDTH_OR_PROFILE"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
