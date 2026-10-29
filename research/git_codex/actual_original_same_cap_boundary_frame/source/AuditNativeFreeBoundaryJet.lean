import NativeFreeBoundaryJetCore
import NormalizedMarkedComparisonTarget
import OriginalMarkedComparisonTarget
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualNativeFreeBoundaryJetGate
theorem native_only : ActualOriginalSameCapBoundaryFrame.nativeFreeBoundaryJetTarget :=
  ActualOriginalSameCapBoundaryFrame.nativeFreeBoundaryJetTarget_holds
end Poincare4D.ActualNativeFreeBoundaryJetGate
#print axioms Poincare4D.ActualNativeFreeBoundaryJetGate.native_only
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeFreeBoundaryJetTarget,`NormalizedMarkedComparisonTarget,
    `NativeFreeBoundaryJetCore,`OriginalMarkedComparisonTarget,`AuditNativeFreeBoundaryJet]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeFreeBoundaryJet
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalSameCapBoundaryFrame.nativeFreeBoundaryJetTarget_holds]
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
  for n in #[`Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion.jets,
    `Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion.source_sub,
    `Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion.H,
    `Poincare4D.ActualGlobalPlumbingCompatibility.PlumbingJetData.free,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.jets,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.H] do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let some ci := env.find? `Poincare4D.ActualOriginalSameCapBoundaryFrame.nativeFreeBoundaryJetTarget_holds
    | throwError "Missing producer"
  unless ci.type == mkConst `Poincare4D.ActualOriginalSameCapBoundaryFrame.nativeFreeBoundaryJetTarget do
    throwError "Native jet raw changed"
  if (env.find? `Poincare4D.ActualOriginalSameCapBoundaryFrame.normalizedMarkedComparisonTarget_holds).isSome then
    throwError "Partial checkpoint must not claim full comparison"
  liftIO <| IO.println "SUPPLIED nativeFreeBoundaryJetTarget"
  liftIO <| IO.println "UNSUPPLIED normalizedMarkedComparisonTarget"
  if (env.find? `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonPairTarget_holds).isSome then
    throwError "Native jet leaf must not claim original full comparison"
  liftIO <| IO.println "UNSUPPLIED originalSameCapMarkedComparisonPairTarget"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
