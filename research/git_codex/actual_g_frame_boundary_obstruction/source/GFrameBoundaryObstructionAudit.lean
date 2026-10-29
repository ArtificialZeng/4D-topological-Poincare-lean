import GFrameBoundaryObstructionMain
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualGFrameBoundaryObstructionGate
theorem exact_criterion : ActualGFrameBoundaryObstruction.actualGFrameBoundaryObstructionTarget :=
  ActualGFrameBoundaryObstruction.actualGFrameBoundaryObstructionTarget_holds
end Poincare4D.ActualGFrameBoundaryObstructionGate
#print axioms Poincare4D.ActualGFrameBoundaryObstructionGate.exact_criterion

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`GFrameBoundaryObstructionTarget,
    `GFrameBoundaryObstructionCore, `GFrameBoundaryObstructionMain,
    `GFrameBoundaryObstructionAudit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `GFrameBoundaryObstructionAudit
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualGFrameBoundaryObstruction.actualGFrameBoundaryObstructionTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure constant {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[`Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion.v,
    `Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion.frame_smooth,
    `Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion.jets,
    `Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion.source_sub,
    `Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion.source_rank,
    `Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion.source_interior,
    `Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion.H,
    `Poincare4D.ActualGlobalPlumbingCompatibility.PlumbingJetData.free,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.jets,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.H,
    `Poincare4D.ActualSmoothNormalTrivialization.smoothBasisCoordinates_of_sections,
    `Poincare4D.ActualSmoothNormalTrivialization.quotientSection_contMDiffAt,
    `Poincare4D.ActualIntegerFramingObstruction.diskTrivialization,
    `Poincare4D.ActualIntegerFramingObstruction.diskTrivialization_linear,
    `Poincare4D.ActualNormalTransition.trueNormalQuotientEquiv,
    `Poincare4D.ActualNormalQuotientBundle.normalTotalTopology,
    `Poincare4D.ActualNormalQuotientBundle.nativeQuotient,
    `Poincare4D.ActualWhitneyBoundaryExtension.expanded_actual_boundary_extension_consumer,
    `Poincare4D.ActualGFrameBoundaryObstruction.gFrameCoordinates,
    `Poincare4D.ActualGFrameBoundaryObstruction.gFrameCoordinates_boundary_reading] do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let some ci := env.find? `Poincare4D.ActualGFrameBoundaryObstruction.actualGFrameBoundaryObstructionTarget_holds
    | throwError "Missing producer"
  unless ci.type == mkConst `Poincare4D.ActualGFrameBoundaryObstruction.actualGFrameBoundaryObstructionTarget do
    throwError "Exact raw criterion changed"
  liftIO <| IO.println "EXACT_RAW actualGFrameBoundaryObstructionTarget"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
