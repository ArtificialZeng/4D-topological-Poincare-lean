import RelativeNormalConsumer
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeFiniteNormalRegularizationGate
theorem supplied_actual_raw : ActualRelativeFiniteNormalRegularization.relativeFiniteNormalRegularizationTarget :=
  ActualRelativeFiniteNormalRegularization.relativeFiniteNormalRegularizationTarget_holds
end Poincare4D.ActualRelativeFiniteNormalRegularizationGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RelativeNormalTarget, `RelativeNormalSard, `RelativeNormalFinite,
    `RelativeNormalMain, `RelativeNormalConsumer, `AuditRelativeNormal]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditRelativeNormal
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
  let producer := `Poincare4D.ActualRelativeFiniteNormalRegularization.relativeFiniteNormalRegularizationTarget_holds
  let target := `Poincare4D.ActualRelativeFiniteNormalRegularization.relativeFiniteNormalRegularizationTarget
  let some ci := env.find? producer | throwError "Missing producer"
  unless ci.type == mkConst target do throwError "Changed frozen primitive raw"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[producer,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.expanded_relative_normal_consumer]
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
    `Poincare4D.ActualRelativeFiniteNormalRegularization.fieldPerturbation,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.fieldZeroSet,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.activeSet,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.dividedField,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.dividedField_smoothOn,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.activeSet_open,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.perturbation_smooth,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.derivative_at_actual_zero,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.exists_small_regular_parameter,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.derivative_equivalence,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.derivative_det_ne_zero,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.compact_zero_finite,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.perturbation_protected,
    `Poincare4D.ActualRelativeFiniteNormalRegularization.perturbation_uniform_distance,
    `DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph,
    `ContDiffAt.toOpenPartialHomeomorph,
    `ContDiffAt.mem_toOpenPartialHomeomorph_source,
    `IsCompact.finite,
    `isDiscrete_iff_forall_mem_exists_isOpen]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_OPEN_DOMAIN_SARD_PARAMETER_TRUE_DIFFERENTIAL_REAL_IFT_COMPACT_FINITE_ZEROS_PROTECTED_MASK_NO_ORIGINAL_FIELD_CLAIM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 STD3 {allowed}"
