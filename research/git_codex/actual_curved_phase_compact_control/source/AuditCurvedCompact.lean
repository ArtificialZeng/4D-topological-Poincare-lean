import CurvedCompactMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseCompactControlGate
theorem checked_compact : ActualCurvedPhaseCompactControl.curvedPhaseCompactControlTarget :=
  ActualCurvedPhaseCompactControl.actual_curved_phase_compact_control
end Poincare4D.ActualCurvedPhaseCompactControlGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`CurvedCompactTarget,`CurvedCompactContinuity,
    `CurvedCompactCore,`CurvedCompactMain,`AuditCurvedCompact]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditCurvedCompact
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
    `Poincare4D.ActualCurvedPhaseCompactControl.actual_curved_phase_compact_control,
    `Poincare4D.ActualCurvedPhaseCompactControl.actual_curved_phase_joint_continuity]
  let targets : Array Name := #[
    `Poincare4D.ActualCurvedPhaseCompactControl.curvedPhaseCompactControlTarget,
    `Poincare4D.ActualCurvedPhaseCompactControl.curvedPhaseJointContinuityTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    let some _ := env.find? targets[i]! | throwError "Missing frozen raw"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let literal := `Poincare4D.ActualCurvedPhaseCompactControl.actual_curved_phase_compact_control_literal
  let some li := env.find? literal | throwError "Missing literal consumer"
  let some (.defnInfo ti) := env.find? targets[0]! | throwError "Missing compact raw definition"
  unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal raw type"
  liftIO <| IO.println s!"LITERAL {literal} {targets[0]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ #[literal,
    `Poincare4D.ActualCurvedPhaseCompactControlGate.checked_compact]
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
    `Poincare4D.ActualCurvedPhaseCompactControl.curvedPhaseCompactControlTarget_holds,
    `Poincare4D.ActualCurvedPhaseCompactControl.curvedPhaseJointContinuityTarget_holds,
    `Poincare4D.ActualCurvedPhaseCompactControl.compact_small_parameter_exclusion,
    `Poincare4D.ActualCurvedTorusPhaseReduction.actual_curved_phase_unique_zero,
    `Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhaseUniqueZeroTarget_holds,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseReduced,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseA,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseB,
    `Poincare4D.ClosedBoundaryTwistPatch.cutoff,
    `Poincare4D.ClosedBoundaryTwistPatch.cutoff_smooth,
    `Poincare4D.ClosedBoundaryTwistPatch.cutoff_bounds,
    `Poincare4D.ClosedBoundaryTwistPatch.cutoff_one,
    `IsCompact.prod,`IsCompact.inter_right,`isCompact_univ,`CompactIccSpace.isCompact_Icc,
    `isCompact_singleton,`generalized_tube_lemma,`Metric.isOpen_iff]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_JOINT_PHASE_CONTINUITY_COMPACT_EMPTY_ALLOWED_ZERO_EXCLUSION_ARBITRARY_OPEN_NEIGHBORHOOD_DELTA_INDEPENDENT_OF_M_NO_LOCAL_IFT_OR_COUNT_CLAIM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 1 STD3 {allowed}"
