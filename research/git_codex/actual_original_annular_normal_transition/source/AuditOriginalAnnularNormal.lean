import OriginalAnnularNormalForget
import AnnularNormalCircleLoop
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalAnnularNormalTransitionGate
open Poincare4D.ActualOriginalAnnularNormalTransition
theorem gate_actual_original_inputs : originalAnnularNormalPairTarget :=
  originalAnnularNormalPairTarget_holds
example : annularNormalTransitionTarget := annularNormalTransitionTarget_holds
example : annularNativeNormalComparisonTarget := annularNativeNormalComparisonTarget_holds
example : originalAnnularNormalFromReadyTarget := originalAnnularNormalFromReadyTarget_holds
example := originalAnnularNormalCapReady_forget
example := originalAnnularNormalCapPair_forget
example := @actualNormalCircleLoop_operator
example := @actualNormalCircleLoop_continuous
example := @actualNormalCircleLoop_inverse_continuous
end Poincare4D.ActualOriginalAnnularNormalTransitionGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`AnnularNormalTransitionTarget, `OriginalAnnularNormalTarget, `AnnularNormalDerivativeCore, `AnnularNormalBlockCore, `AnnularNativeComparisonCore, `AnnularNormalCircleLoop, `OriginalAnnularNormalCore, `OriginalAnnularNormalMain, `OriginalAnnularNormalForget, `AuditOriginalAnnularNormal]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalAnnularNormal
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
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalAnnularNormalTransition.originalAnnularNormalPairTarget_holds,
    `Poincare4D.ActualOriginalAnnularNormalTransition.actualNormalCircleLoop_operator,
    `Poincare4D.ActualOriginalAnnularNormalTransition.actualNormalCircleLoop_inverse_continuous]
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
    `Poincare4D.ActualOriginalResidualPlumbingOverlap.originalAnnularOverlapPairTarget_holds,
    `Poincare4D.ActualOriginalAnnularNormalTransition.actualDerivative_horizontal,
    `Poincare4D.ActualOriginalAnnularNormalTransition.actualDerivative_continuous,
    `Poincare4D.ActualOriginalAnnularNormalTransition.actualNormalBlock,
    `Poincare4D.ActualOriginalAnnularNormalTransition.actualNormalBlock_inverse_continuous,
    `Poincare4D.ActualOriginalAnnularNormalTransition.original_annular_native_chain,
    `Poincare4D.ActualOriginalAnnularNormalTransition.actual_native_normal_comparison,
    `Poincare4D.ActualOriginalAnnularNormalTransition.all_original_normal_transitions,
    `Poincare4D.ActualOriginalAnnularNormalTransition.originalAnnularNormalFromReadyTarget_holds,
    `Poincare4D.ActualOriginalAnnularNormalTransition.annularCirclePoint,
    `Poincare4D.ActualNormalTransition.normalChangeEquiv,
    `Poincare4D.ActualNormalTransition.normalChange_cocycle,
    `Poincare4D.ActualNormalTransition.trueNormalQuotientEquiv,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.jet,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.zero,
    `Poincare4D.ActualOriginalResidualPlumbingOverlap.AnnularOverlap.zero_formula,
    `Poincare4D.ActualOriginalResidualPlumbingOverlap.AnnularOverlap.local_diffeomorph,
    `Poincare4D.ActualDoublePointNormalForm.transport_apply,
    `mfderiv_comp,
    `mfderiv_eq_fderiv,
    `IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv,
    `NormedRing.inverse_continuousAt]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalAnnularNormalTransition.annularNormalTransitionTarget_holds,
        `Poincare4D.ActualOriginalAnnularNormalTransition.annularNormalTransitionTarget),
      (`Poincare4D.ActualOriginalAnnularNormalTransition.annularNativeNormalComparisonTarget_holds,
        `Poincare4D.ActualOriginalAnnularNormalTransition.annularNativeNormalComparisonTarget),
      (`Poincare4D.ActualOriginalAnnularNormalTransition.originalAnnularNormalFromReadyTarget_holds,
        `Poincare4D.ActualOriginalAnnularNormalTransition.originalAnnularNormalFromReadyTarget),
      (`Poincare4D.ActualOriginalAnnularNormalTransition.originalAnnularNormalPairTarget_holds,
        `Poincare4D.ActualOriginalAnnularNormalTransition.originalAnnularNormalPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
