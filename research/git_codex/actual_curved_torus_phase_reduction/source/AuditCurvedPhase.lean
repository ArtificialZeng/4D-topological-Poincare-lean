import CurvedPhaseMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedTorusPhaseReductionGate
theorem checked_physical : ActualCurvedTorusPhaseReduction.curvedPhasePhysicalTarget :=
  ActualCurvedTorusPhaseReduction.actual_curved_phase_physical
end Poincare4D.ActualCurvedTorusPhaseReductionGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`CurvedPhaseTarget,`CurvedPhaseAlgebra,`CurvedPhaseZero,
    `CurvedPhaseJet,`CurvedPhasePhysical,`CurvedPhaseMain,`AuditCurvedPhase]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditCurvedPhase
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
    `Poincare4D.ActualCurvedTorusPhaseReduction.actual_curved_phase_physical,
    `Poincare4D.ActualCurvedTorusPhaseReduction.actual_curved_phase_unique_zero,
    `Poincare4D.ActualCurvedTorusPhaseReduction.actual_curved_phase_jet]
  let targets : Array Name := #[
    `Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhasePhysicalTarget,
    `Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhaseUniqueZeroTarget,
    `Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhaseJetTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    let some _ := env.find? targets[i]! | throwError "Missing frozen raw"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let literal := `Poincare4D.ActualCurvedTorusPhaseReduction.actual_curved_phase_physical_literal
  let some li := env.find? literal | throwError "Missing literal consumer"
  let some (.defnInfo ti) := env.find? targets[0]! | throwError "Missing physical raw definition"
  unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed literal raw type"
  liftIO <| IO.println s!"LITERAL {literal} {targets[0]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ #[literal,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseLift_joint_smooth,
    `Poincare4D.ActualCurvedTorusPhaseReductionGate.checked_physical]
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
    `Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhasePhysical_of_incidence,
    `Poincare4D.ActualCurvedTorusPhaseReduction.curved_equation_phase,
    `Poincare4D.ActualCurvedTorusPhaseReduction.patch_first_factor,
    `Poincare4D.ActualCurvedTorusPhaseReduction.patch_normal_factors,
    `Poincare4D.ActualCurvedTorusPhaseReduction.normal_expression_factor,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseLift_exp,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phase_exp_re,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phase_exp_im,
    `Poincare4D.ActualCurvedTorusPhaseReduction.circle_squares,
    `Poincare4D.ActualCurvedTorusPhaseReduction.beta_im_ne_zero,
    `Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhaseUniqueZeroTarget_holds,
    `Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhaseJetTarget_holds,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseLift_smooth,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseLift_joint_smooth,
    `Poincare4D.ActualCurvedTorusPhaseReduction.cutoff_half_deriv,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseLift_zero,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseLift_derivative,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseJacobian_matrix,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseJacobian_det,
    `Poincare4D.ActualUnitCapCurvedTorusIncidence.actual_unit_cap_curved_torus_incidence,
    `Poincare4D.ActualUnitCapCurvedTorusIncidence.unitCapCurvedTorusIncidenceTarget_holds,
    `Poincare4D.ActualUnitCapCurvedTorusIncidence.chart_torus_iff,
    `Poincare4D.ActualUnitCapCurvedTorusIncidence.normal_circle_norm_one_iff,
    `Poincare4D.ActualUnitCapCurvedTorusIncidence.normal_circle_norm_sq,
    `Poincare4D.ClosedBoundaryTwistPatch.cutoff,
    `Poincare4D.ClosedBoundaryTwistPatch.cutoff_bounds,
    `Poincare4D.ClosedBoundaryTwistPatch.cutoff_one,
    `Poincare4D.ClosedBoundaryTwistPatch.cutoff_smooth,
    `Poincare4D.ClosedBoundaryTwistPatch.amplitude_deriv,
    `Poincare4D.ClosedBoundaryTwistPatch.amplitude_deriv_low_closed,
    `Poincare4D.ActualIntegerFrequencyTwistPatch.multiPatch,
    `Poincare4D.ActualIntegerFrequencyTwistPatch.angle_m,
    `Circle.exp,`Real.hasDerivAt_sin,`Real.hasDerivAt_cos,
    `LinearMap.det_toMatrix,`Matrix.det_fin_two]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_CURVED_PHYSICAL_PHASE_V0_FACTOR_EPS0_UNIQUE_CIRCLE_ROOT_TRUE_SMOOTH_JACOBIAN_NO_PERTURBATION_COUNT_ZERO_CLAIM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 3 LITERALS 1 STD3 {allowed}"
