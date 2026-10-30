import MarkedBoundaryPlacementMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryPlacementGate
open ActualOriginalMarkedBoundaryPlacement
theorem actual_open_placement : markedBoundaryPlacementTarget := markedBoundaryPlacementTarget_holds
end Poincare4D.ActualOriginalMarkedBoundaryPlacementGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`MarkedBoundaryPlacementTarget,`MarkedOpenCarrierRoomCore,`MarkedBoundaryPlacementMain,`AuditMarkedBoundaryPlacement]
  let mut count := 0
  let mut gen := 0
  let mut priv := 0
  for (n,ci) in env.constants.toList do
    let module := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditMarkedBoundaryPlacement
    if owned.contains module then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if n.isInternalDetail then gen := gen+1
      if isPrivateName n then priv := priv+1
      liftIO <| IO.println s!"AUDIT {module} {n} {axs}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      let values : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in values.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[`Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedOpenCarrierRoom,
    `Poincare4D.ActualMarkedBoundaryRefinement.restrictMarkedBoundarySolidTorus,
    `Poincare4D.ActualMarkedBoundaryRefinement.closed_parameters_mem_room,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.MarkedBoundaryRefinement.whole_product_clear,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.MarkedBoundaryRefinement.whole_cap_recognition,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus.zero,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus.smooth] do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let some ci := env.find? `Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget_holds | throwError "Missing actual placement producer"
  unless ci.type == mkConst `Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget do
    throwError "Changed frozen placement raw type"
  liftIO <| IO.println "SUPPLIED markedBoundaryPlacementTarget"
  liftIO <| IO.println "ORIGINAL_SAME_SDR_U_CONSUMER_NOT_SUPPLIED_BY_THIS_GENERIC_CHECKPOINT"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}; GENERIC_CALLER_OPEN_PLACEMENT"
