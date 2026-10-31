import SameGMarkedRadialGaugeMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.AuditMarkedGaugePhysicalGate
open ActualSameGMarkedRadialGauge
theorem supplied_0 : sameGMarkedRadialGaugeTarget := sameGMarkedRadialGaugeTarget_holds
end Poincare4D.AuditMarkedGaugePhysicalGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SameGMarkedRadialGaugeMain, `AuditMarkedGaugePhysical]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditMarkedGaugePhysical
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
  let mut stack : Array Name := #[`Poincare4D.ActualSameGMarkedRadialGauge.sameGMarkedRadialGaugeTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualSameGMarkedRadialGauge.markedCoordinateRadialGaugeTarget_holds,
    `Poincare4D.ActualMarkedRadialGaugeAmbient.markedGaugeAmbientTarget_holds,
    `Poincare4D.ActualMarkedRadialGaugeAmbient.ambientOfCoordinate,
    `Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget_holds,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.MarkedBoundaryRefinement.whole_cap_recognition,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.MarkedBoundaryRefinement.whole_product_clear,
    `Poincare4D.ActualParametricRadialShell.parametricRadialShellTarget_holds,
    `Poincare4D.ActualMarkedRadialGaugeParameters.markedRadialParametersTarget_holds,
    `Poincare4D.ActualSameGMarkedRadialGauge.markedGaugeBaseTarget_holds,
    `Poincare4D.ActualSameGMarkedRadialGauge.normalGaugeBoundsTarget_holds]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualSameGMarkedRadialGauge.sameGMarkedRadialGaugeTarget_holds, `Poincare4D.ActualSameGMarkedRadialGauge.sameGMarkedRadialGaugeTarget)] do
    let some ci := env.find? p | throwError "Missing actual producer {p}"
    unless ci.type == mkConst t do throwError "Changed exact frozen raw type {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  if seen.contains `PartialDiffeomorph.exists_diffeomorph_family_extension then
    throwError "Rejected infinity-smooth extension in TOP-only physical gauge"

  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
