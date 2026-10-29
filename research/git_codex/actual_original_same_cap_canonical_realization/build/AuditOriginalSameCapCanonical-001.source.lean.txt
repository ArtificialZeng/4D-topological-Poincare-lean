import OriginalSameCapCanonicalPairForget
import AuditOriginalIncomingOrientation
import AuditOriginalSameCapRealized
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapCanonicalGate
open ActualOriginalSameCapCanonicalRealization
theorem original_only : originalSameCapCanonicalPairTarget := originalSameCapCanonicalPairTarget_holds
theorem preserve_same_witness : originalSameCapCanonicalForgetTarget := originalSameCapCanonicalForgetTarget_holds
end Poincare4D.ActualOriginalSameCapCanonicalGate
#print axioms Poincare4D.ActualOriginalSameCapCanonicalGate.original_only

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalSameCapCanonicalTarget, `OriginalSameCapCanonicalForgetTarget, `SameCapCanonicalInsideOpenCore, `OriginalSameCapCanonicalReadyCore, `OriginalSameCapCanonicalMain, `OriginalSameCapCanonicalForget, `OriginalSameCapCanonicalPairForget, `AuditOriginalSameCapCanonical]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalSameCapCanonical
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected wholesale NativeInterior alias imported"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalPairTarget_holds,`Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalPairForgetTarget_holds,`Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalForgetTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalFromReadyTarget_holds,
    `Poincare4D.ActualOriginalSameCapCanonicalRealization.normalized_realized_inside_open,
    `Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalForgetTarget_holds,
    `Poincare4D.ActualOriginalSameCapCompatibleRealization.originalSameCapRealizedPairTarget_holds,
    `Poincare4D.ActualOriginalSameCapCompatibleRealization.originalSameCapRealizedFromReadyTarget_holds,
    `Poincare4D.ActualOriginalSameCapCompatibleRealization.produce_same_cap_compatible_packet,
    `Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget_holds,
    `Poincare4D.ActualLocalFamilyNativeOrientation.localFamilyOrientationTarget_holds,
    `Poincare4D.ActualCanonicalPlumbingRealization.actualCanonicalPlumbingRealizationTarget_holds,
    `Poincare4D.ActualGlobalSourceNormalization.rawOrientedGlobalSourceConsumer,
    `Poincare4D.ActualRealizedCutCallerConfinement.realizedCutInsideOpenTarget_holds,
    `Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImagePairTarget_holds,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.core_subset,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.domain_open,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.ieFamily,
    `Poincare4D.ThreeStageSmoothAtlas.lChartedSpace,
    `Poincare4D.ThreeStageSmoothAtlas.lIsManifold,
    `DifferentialGeometry.ManifoldOrientation.mk]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[(`Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalPairTarget_holds, `Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalPairTarget),
    (`Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalFromReadyTarget_holds, `Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalFromReadyTarget),
    (`Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalForgetTarget_holds, `Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalForgetTarget),
    (`Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalPairForgetTarget_holds, `Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalPairForgetTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Changed exact frozen raw type {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
