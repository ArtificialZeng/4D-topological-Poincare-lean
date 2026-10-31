import ProtectedAmbientMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedAmbientGate
open ActualSameGProtectedAmbientCollar
theorem actual_protected_ambient : protectedAmbientCollarTarget := protectedAmbientCollarTarget_holds
end Poincare4D.ActualProtectedAmbientGate
#print axioms Poincare4D.ActualProtectedAmbientGate.actual_protected_ambient

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ProtectedAmbientTarget, `ProtectedMarkedCarrier, `ProtectedAmbientCore, `ProtectedAmbientMain, `AuditProtectedAmbient]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditProtectedAmbient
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
  let mut stack : Array Name := #[`Poincare4D.ActualSameGProtectedAmbientCollar.protectedAmbientCollarTarget_holds,
    `Poincare4D.ActualSameGProtectedAmbientCollar.protectedMarkedCarrierTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualSameGProtectedAmbientCollar.protectedMarkedCarrierTarget_holds,
    `Poincare4D.ActualSameGProtectedAmbientCollar.protected_physical_open,
    `Poincare4D.ActualSameGProtectedAmbientCollar.protected_physical_no_g,
    `Poincare4D.ActualSameGProtectedAmbientCollar.protected_cap_recognition,
    `Poincare4D.ActualSameGProtectedAmbientCollar.protected_axis_in_coordinates,
    `Poincare4D.ActualSameGProtectedAmbientCollar.actual_protected_coordinate,
    `Poincare4D.ActualSameGProtectedAmbientCollar.enlargeSupportCarrier,
    `Poincare4D.ActualSameGProtectedAmbientCollar.protectedAmbientCollar_of_carrier,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.MarkedBoundaryRefinement.whole_cap_recognition,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.MarkedBoundaryRefinement.whole_product_clear,
    `Poincare4D.ActualSameGSupportedAmbientCollar.sameGSupportedAmbientCollar_of_coordinate,
    `Poincare4D.ActualAnnularCompactSupportedIsotopy.annularCompactSupportedTarget_holds,
    `Poincare4D.ActualCompactChartAmbientExtension.compactChartAmbientExtensionTarget_holds,
    `Poincare4D.ActualSameGSupportedAmbientCollar.actual_supported_initial_in_chart,
    `PartialDiffeomorph.exists_diffeomorph_family_extension]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualSameGProtectedAmbientCollar.protectedMarkedCarrierTarget_holds,
       `Poincare4D.ActualSameGProtectedAmbientCollar.protectedMarkedCarrierTarget),
      (`Poincare4D.ActualSameGProtectedAmbientCollar.protectedAmbientCollarTarget_holds,
       `Poincare4D.ActualSameGProtectedAmbientCollar.protectedAmbientCollarTarget)] do
    let some ci := env.find? p | throwError "Missing actual producer {p}"
    unless ci.type == mkConst t do throwError "Changed exact frozen raw type {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"

  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
