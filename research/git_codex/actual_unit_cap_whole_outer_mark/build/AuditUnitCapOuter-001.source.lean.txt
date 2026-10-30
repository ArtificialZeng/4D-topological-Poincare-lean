import OriginalUnitWholeOuterConsumer
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.UnitCapOuterGate
open ActualUnitCapWholeOuterMark ActualOriginalUnitWholeOuterAssembly
theorem original_only : originalUnitWholeOuterPairTarget := originalUnitWholeOuterPairTarget_holds
theorem same_witness_forget : originalUnitWholeOuterForgetTarget := originalUnitWholeOuterForgetTarget_holds
end Poincare4D.UnitCapOuterGate
#print axioms Poincare4D.UnitCapOuterGate.original_only

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`UnitCapOuterTarget, `UnitCapOuterCore, `OriginalUnitWholeOuterTarget, `OriginalUnitWholeOuterCore, `OriginalUnitWholeOuterMain, `OriginalUnitWholeOuterConsumer, `AuditUnitCapOuter]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUnitCapOuter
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
  let mut stack : Array Name := #[`Poincare4D.ActualUnitCapWholeOuterMark.originalUnitWholeOuterPairTarget_holds, `Poincare4D.ActualUnitCapWholeOuterMark.originalUnitWholeOuterForgetTarget_holds, `Poincare4D.ActualUnitCapWholeOuterMark.originalUnitWholeOuterPairForgetTarget_holds, `Poincare4D.ActualUnitCapWholeOuterMark.unitWholeOuterMarkTarget_holds]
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
  let required : Array Name := #[
    `Poincare4D.ActualUnitCapWholeOuterMark.wholeOuterFormula,
    `Poincare4D.ActualUnitCapWholeOuterMark.withWholeOuterMark,
    `Poincare4D.ActualUnitCapWholeOuterMark.unitBoundary_frontier,
    `Poincare4D.ActualUnitCapWholeOuterMark.unitWholeOuterInsideOpenTarget_holds,
    `Poincare4D.ActualUnitCapWholeOuterMark.unitWholeOuterMarkTarget_holds,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCutTarget_holds,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCutInsideOpenTarget_holds,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.ActualSourceFootNormalization.exterior,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.ActualSourceFootNormalization.outside_eq,
    `Poincare4D.ActualWholeFiniteCutComparison.WholeFiniteCutComparison.frontier,
    `Poincare4D.ActualOriginalUnitWholeOuterAssembly.normalizedRealizedWithUnitWholeOuter_of_inside,
    `Poincare4D.ActualOriginalUnitWholeOuterAssembly.normalizedRealizedWithUnitWholeOuter_forget,
    `Poincare4D.ActualOriginalUnitWholeOuterAssembly.originalUnitWholeOuterFromReady_of_inside,
    `Poincare4D.ActualOriginalUnitWholeOuterAssembly.originalUnitWholeOuterPair_of_inside,
    `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.originalBoundaryNonlinearPairTarget_holds]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
    (`Poincare4D.ActualUnitCapWholeOuterMark.unitWholeOuterMarkTarget_holds, `Poincare4D.ActualUnitCapWholeOuterMark.unitWholeOuterMarkTarget),
    (`Poincare4D.ActualUnitCapWholeOuterMark.unitWholeOuterInsideOpenTarget_holds, `Poincare4D.ActualUnitCapWholeOuterMark.unitWholeOuterInsideOpenTarget),
    (`Poincare4D.ActualUnitCapWholeOuterMark.originalUnitWholeOuterFromReadyTarget_holds, `Poincare4D.ActualOriginalUnitWholeOuterAssembly.originalUnitWholeOuterFromReadyTarget),
    (`Poincare4D.ActualUnitCapWholeOuterMark.originalUnitWholeOuterPairTarget_holds, `Poincare4D.ActualOriginalUnitWholeOuterAssembly.originalUnitWholeOuterPairTarget),
    (`Poincare4D.ActualUnitCapWholeOuterMark.originalUnitWholeOuterForgetTarget_holds, `Poincare4D.ActualOriginalUnitWholeOuterAssembly.originalUnitWholeOuterForgetTarget),
    (`Poincare4D.ActualUnitCapWholeOuterMark.originalUnitWholeOuterPairForgetTarget_holds, `Poincare4D.ActualOriginalUnitWholeOuterAssembly.originalUnitWholeOuterPairForgetTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Changed exact frozen raw type {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
