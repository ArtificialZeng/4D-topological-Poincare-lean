import CallerCutOriginalContextCheck
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRealizedCutCallerConfinementGate
open Poincare4D.ActualRealizedCutCallerConfinement
theorem gate_cut_caller : realizedCutInsideOpenTarget := realizedCutInsideOpenTarget_holds
end Poincare4D.ActualRealizedCutCallerConfinementGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RealizedCutInsideOpenTarget, `RealizedCutInsideOpenCore, `CallerCutOriginalContextCheck, `AuditRealizedCutInsideOpen]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditRealizedCutInsideOpen
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count+1
      if isPrivateName n then privateCount := privateCount+1
      if n.isInternalDetail then generated := generated+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let oldConstant := `Poincare4D.ManifoldRelativeCompletion.mem_nativeInteriorChart_source
  let currentConstant := `Poincare4D.ActualNativeInteriorPair.nativeInteriorPoint
  let some oldIdx := env.getModuleIdxFor? oldConstant | throwError "Missing exact restored old chart constant"
  let some currentIdx := env.getModuleIdxFor? currentConstant | throwError "Current native chart constant was lost"
  let oldModule := env.header.moduleNames[oldIdx.toNat]!
  let currentModule := env.header.moduleNames[currentIdx.toNat]!
  unless oldModule == `CapPairingCompletionCharts do
    throwError "Completion chart constant came from unexpected module {oldModule}"
  unless currentModule == `NativeInteriorCharts do
    throwError "Current chart provider was substituted: {currentModule}"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected wholesale chart alias was loaded"
  liftIO <| IO.println s!"EXACT_EXISTING_PROVIDER {oldConstant} {oldModule} PRESERVED {currentConstant} {currentModule}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualRealizedCutCallerConfinement.realizedCutInsideOpenTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe in transitive closure: {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ManifoldRelativeCompletion.mem_nativeInteriorChart_source,
    `Poincare4D.ActualRealizedCutCallerConfinement.fixed_compatible_caller_radius,
    `Poincare4D.ActualRealizedCutCallerConfinement.realized_cut_range_in_caller,
    `Poincare4D.ActualImmersedNormalThickening.compact_source_normal_radius,
    `Poincare4D.ActualRealizedPlumbingCut.actualRealizedCutTarget_holds,
    `Poincare4D.ActualRealizedPlumbingCut.actualRealizedCutTarget,
    `Poincare4D.ActualRealizedPlumbingCut.RealizedCut,
    `Poincare4D.ActualRealizedPlumbingCut.RealizedCut.realization,
    `Poincare4D.ActualRealizedPlumbingCut.RealizedCut.realization_mk,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.smooth,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.zero,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.source_sub,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.open_Omega,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.rho_pos,
    `Poincare4D.ActualPlumbingCollisionClassification.CompactParameters,
    `Poincare4D.ActualPlumbingCollisionClassification.PrescribedPlumbingQuotient,
    `Poincare4D.ActualPlumbingCollisionClassification.actualPlumbingCollisionTarget_holds,
    `Poincare4D.ActualPlumbingCutPresentation.actualOriginalCutPresentationTarget_holds,
    `ContinuousOn.isOpen_inter_preimage,
    `Quotient.inductionOn,
    `generalized_tube_lemma]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let producer := `Poincare4D.ActualRealizedCutCallerConfinement.realizedCutInsideOpenTarget_holds
  let raw := `Poincare4D.ActualRealizedCutCallerConfinement.realizedCutInsideOpenTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
