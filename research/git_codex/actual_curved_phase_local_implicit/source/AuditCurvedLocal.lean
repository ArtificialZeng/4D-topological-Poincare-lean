import CurvedLocalMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseLocalImplicitGate
theorem checked_local : ActualCurvedPhaseLocalImplicit.curvedPhaseLocalImplicitTarget :=
  ActualCurvedPhaseLocalImplicit.actual_curved_phase_local_implicit
end Poincare4D.ActualCurvedPhaseLocalImplicitGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`CurvedLocalTarget,`CurvedLocalLinear,`CurvedLocalCore,
    `CurvedLocalMain,`AuditCurvedLocal]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditCurvedLocal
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
  let producers : Array Name := #[`Poincare4D.ActualCurvedPhaseLocalImplicit.actual_curved_phase_local_implicit]
  let targets : Array Name := #[`Poincare4D.ActualCurvedPhaseLocalImplicit.curvedPhaseLocalImplicitTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    let some _ := env.find? targets[i]! | throwError "Missing frozen raw"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let literal := `Poincare4D.ActualCurvedPhaseLocalImplicit.actual_curved_phase_local_implicit_literal
  let some li := env.find? literal | throwError "Missing literal consumer"
  let some (.defnInfo ti) := env.find? targets[0]! | throwError "Missing raw definition"
  unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed literal raw type"
  liftIO <| IO.println s!"LITERAL {literal} {targets[0]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ #[literal,`Poincare4D.ActualCurvedPhaseLocalImplicitGate.checked_local]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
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
    `Poincare4D.ActualCurvedPhaseLocalImplicit.curvedPhaseLocalImplicitTarget_holds,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.phaseJacobian_isInvertible,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.phaseJacobianInverse,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.phasePartial,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.phasePartial_hasFDerivAt,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.phasePartial_eq_fderiv,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.phasePartial_base,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.phasePartial_continuous,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.phasePartial_regular_near,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseLift_joint_smooth,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseLift_derivative,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseLift_zero,
    `Poincare4D.ActualCurvedTorusPhaseReduction.beta_im_ne_zero,
    `ContinuousLinearMap.IsInvertible.of_inverse,
    `ContinuousLinearMap.IsInvertible.eventually_nhds,
    `ContDiffAt.implicitFunction,
    `ContDiffAt.implicitFunction_apply_self,
    `ContDiffAt.contDiffAt_implicitFunction,
    `ContDiffAt.eventually_apply_implicitFunction,
    `ContDiffAt.eventually_apply_eq_iff_implicitFunction,
    `ContDiffAt.eventually,
    `ContDiff.continuous_fderiv]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_COMMON_EPSILON_LOCAL_PHASE_ROOT_UNIQUE_TRANSVERSE_TRUE_IFT_NO_FREQUENCY_OR_ROOT_INPUT_NO_GLOBAL_COUNT_OR_WHITNEY_CLAIM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
