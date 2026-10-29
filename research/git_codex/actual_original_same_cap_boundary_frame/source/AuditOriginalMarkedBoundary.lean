import OriginalMarkedBoundaryForget
import AuditOriginalSameCapCanonical
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrameGate
open ActualOriginalSameCapBoundaryFrame
theorem original_only : originalSameCapMarkedBoundaryPairTarget := originalSameCapMarkedBoundaryPairTarget_holds
theorem preserve_same_witness : originalSameCapMarkedBoundaryForgetTarget := originalSameCapMarkedBoundaryForgetTarget_holds
end Poincare4D.ActualOriginalSameCapBoundaryFrameGate
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrameGate.original_only

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`MarkedBoundaryFrameTarget, `MarkedChartSplittingCore, `MarkedBoundaryContinuityCore, `OriginalMarkedBoundaryTarget, `MarkedQuotientBasisAlgebra, `MarkedQuotientBasisCore, `MarkedBoundaryFrameMain, `OriginalMarkedBoundaryReadyCore, `OriginalMarkedBoundaryMain, `OriginalMarkedBoundaryForget, `AuditOriginalMarkedBoundary]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalMarkedBoundary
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryPairTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryPairForgetTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryForgetTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryFromReadyTarget_holds,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryForgetTarget_holds,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedBoundaryFrameTarget_holds,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedChartSplit_horizontal,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedChartSplit_actual,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.nativeTransport_model,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedQuotientBasis_actual,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.literalNormalBasis_apply,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedColumn_continuous,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedColumn_pullback_continuous,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedQuotientColumn_continuous,
    `Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalPairTarget_holds,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus,
    `Poincare4D.ActualCassonMarkedNullityNextSpec.unit_mem_annulus,
    `Poincare4D.ActualNormalTransition.trueNormalQuotientEquiv,
    `Poincare4D.ActualNormalQuotientBundle.nativeQuotient_continuous,
    `Poincare4D.ActualImmersionNormalFrame.tangent_bundle_transport,
    `Filter.EventuallyEq.mfderiv_eq,
    `mfderiv_comp,
    `Complex.basisOneI,
    `OpenPartialHomeomorph.MDifferentiable.mfderiv,
    `And.imp_right,
    `Exists.imp]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[(`Poincare4D.ActualOriginalSameCapBoundaryFrame.markedBoundaryFrameTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedBoundaryFrameTarget),
    (`Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryFromReadyTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryFromReadyTarget),
    (`Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryPairTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryPairTarget),
    (`Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryForgetTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryForgetTarget),
    (`Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryPairForgetTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryPairForgetTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Changed exact frozen raw type {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
