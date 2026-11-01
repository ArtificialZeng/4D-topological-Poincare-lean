import CurvedGlobalMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseGlobalRootGate
theorem checked_global : ActualCurvedPhaseGlobalRoot.curvedPhaseGlobalForLocalTarget :=
  ActualCurvedPhaseGlobalRoot.actual_curved_phase_global_for_local
end Poincare4D.ActualCurvedPhaseGlobalRootGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`CurvedGlobalTarget,`CurvedGlobalNeighborhood,
    `CurvedGlobalCore,`CurvedGlobalMain,`AuditCurvedGlobal]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditCurvedGlobal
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
    `Poincare4D.ActualCurvedPhaseGlobalRoot.actual_curved_phase_global_for_local,
    `Poincare4D.ActualCurvedPhaseGlobalRoot.actual_curved_phase_global_root]
  let targets : Array Name := #[
    `Poincare4D.ActualCurvedPhaseGlobalRoot.curvedPhaseGlobalForLocalTarget,
    `Poincare4D.ActualCurvedPhaseGlobalRoot.curvedPhaseGlobalPrimitiveTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    let some _ := env.find? targets[i]! | throwError "Missing frozen raw"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let literal := `Poincare4D.ActualCurvedPhaseGlobalRoot.actual_curved_phase_global_root_literal
  let some li := env.find? literal | throwError "Missing literal consumer"
  let some (.defnInfo ti) := env.find? targets[1]! | throwError "Missing primitive raw definition"
  unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal raw type"
  liftIO <| IO.println s!"LITERAL {literal} {targets[1]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ #[literal,
    `Poincare4D.ActualCurvedPhaseGlobalRootGate.checked_global]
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
    `Poincare4D.ActualCurvedPhaseGlobalRoot.curvedPhaseGlobalForLocalTarget_holds,
    `Poincare4D.ActualCurvedPhaseGlobalRoot.curvedPhaseGlobalPrimitiveTarget_holds,
    `Poincare4D.ActualCurvedPhaseGlobalRoot.phaseMap_isOpen,
    `Poincare4D.ActualCurvedPhaseGlobalRoot.phaseNeighborhood,
    `Poincare4D.ActualCurvedPhaseGlobalRoot.phaseNeighborhood_open,
    `Poincare4D.ActualCurvedPhaseGlobalRoot.phaseNeighborhood_root,
    `Poincare4D.ActualCurvedPhaseGlobalRoot.local_ball_box,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.actual_curved_phase_local_implicit,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.curvedPhaseLocalImplicitTarget_holds,
    `Poincare4D.ActualCurvedPhaseCompactControl.actual_curved_phase_compact_control,
    `Poincare4D.ActualCurvedPhaseCompactControl.curvedPhaseCompactControlTarget_holds,
    `Poincare4D.ActualCurvedPhaseCompactControl.compact_small_parameter_exclusion,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseLift_exp,
    `Poincare4D.ActualCurvedTorusPhaseReduction.phaseLift_joint_smooth,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.PhaseLocalRootData.branch_in_ball,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.PhaseLocalRootData.radius_small,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.PhaseLocalRootData.radius_pos,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.PhaseLocalRootData.delta_pos,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.PhaseLocalRootData.branch_c1,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.PhaseLocalRootData.root,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.PhaseLocalRootData.unique,
    `Poincare4D.ActualCurvedPhaseLocalImplicit.PhaseLocalRootData.regular,
    `isLocalHomeomorph_circleExp,
    `IsOpenMap.prodMap,
    `IsOpenMap.id,
    `Prod.dist_eq]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_OPEN_EXP_PRODUCT_COMPACT_EXCLUSION_SAME_LOCAL_BRANCH_GLOBAL_CIRCLE_UNIQUE_ZERO_PRIMITIVE_INTERNAL_ACTUAL_IFT_NO_FREQUENCY_COUNT_CLAIM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 1 STD3 {allowed}"
