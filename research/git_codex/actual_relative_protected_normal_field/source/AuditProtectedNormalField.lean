import ProtectedNormalFieldMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeProtectedNormalFieldGate
theorem actual_mask : ActualRelativeProtectedNormalField.protectedNormalMaskTarget :=
  ActualRelativeProtectedNormalField.actual_protected_normal_mask
theorem actual_field : ActualRelativeProtectedNormalField.protectedFiniteNormalFieldTarget :=
  ActualRelativeProtectedNormalField.actual_protected_finite_normal_field
end Poincare4D.ActualRelativeProtectedNormalFieldGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ProtectedNormalFieldTarget, `ProtectedNormalFieldCore, `ProtectedNormalFieldMain, `AuditProtectedNormalField]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditProtectedNormalField
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"

  let producers : Array Name := #[`Poincare4D.ActualRelativeProtectedNormalField.actual_protected_normal_mask, `Poincare4D.ActualRelativeProtectedNormalField.actual_protected_finite_normal_field]
  let targets : Array Name := #[`Poincare4D.ActualRelativeProtectedNormalField.protectedNormalMaskTarget, `Poincare4D.ActualRelativeProtectedNormalField.protectedFiniteNormalFieldTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed frozen raw"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualRelativeProtectedNormalField.protectedNormalMaskTarget_holds,
    `Poincare4D.ActualRelativeProtectedNormalField.protectedFiniteNormalFieldTarget_holds,
    `exists_contMDiffMap_zero_one_of_isClosed,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.relativeFiniteNormalRegularizationTarget_holds,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.exists_small_regular_parameter,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.compact_zero_finite,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.perturbation_smooth,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.perturbation_protected,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.perturbation_uniform_distance,
    `DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_SMOOTH_MASK_AND_RELATIVE_FINITE_REGULAR_FIELD_PROTECTED_TRACE_PRESERVED_NO_MASK_SUCCESS_INPUT_NO_ZERO_INTEGER"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
