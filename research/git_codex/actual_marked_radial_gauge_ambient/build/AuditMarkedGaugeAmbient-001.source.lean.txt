import MarkedGaugeAmbientMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMarkedRadialGaugeAmbientGate
theorem actual_raw : ActualMarkedRadialGaugeAmbient.markedGaugeAmbientTarget :=
  ActualMarkedRadialGaugeAmbient.markedGaugeAmbientTarget_holds
end Poincare4D.ActualMarkedRadialGaugeAmbientGate
#print axioms Poincare4D.ActualMarkedRadialGaugeAmbientGate.actual_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`MarkedGaugeAmbientTarget, `MarkedGaugeAmbientCore,
    `MarkedGaugeAmbientMain, `AuditMarkedGaugeAmbient]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditMarkedGaugeAmbient
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualMarkedRadialGaugeAmbient.markedGaugeAmbientTarget_holds,
    `Poincare4D.ActualMarkedRadialGaugeAmbient.ambientOfCoordinate_sigma]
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
    `Poincare4D.ActualMarkedRadialGaugeAmbient.gammaChart,
    `Poincare4D.ActualMarkedRadialGaugeAmbient.gammaChart_apply,
    `Poincare4D.ActualMarkedRadialGaugeAmbient.oldMarkedDomain_in_gamma_source,
    `Poincare4D.ActualMarkedRadialGaugeAmbient.gamma_image_in_marked,
    `Poincare4D.ActualMarkedRadialGaugeAmbient.gamma_image_in_U,
    `Poincare4D.ActualMarkedRadialGaugeAmbient.gamma_image_no_g,
    `Poincare4D.ActualMarkedRadialGaugeAmbient.gamma_cap_zero,
    `Poincare4D.ActualMarkedRadialGaugeAmbient.gamma_cap_fixed,
    `Poincare4D.ActualMarkedRadialGaugeAmbient.gamma_g_fixed,
    `Poincare4D.ActualMarkedRadialGaugeAmbient.ambientOfCoordinate,
    `Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget_holds,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundaryShift_eq,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.MarkedBoundaryRefinement.whole_cap_recognition,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.MarkedBoundaryRefinement.whole_product_clear,
    `Poincare4D.ActualOriginalMarkedBoundaryPlacement.PlacedMarkedBoundary.product_in_open,
    `Poincare4D.ActualSameGMarkedRadialGauge.MarkedCoordinateRadialGauge.fixed_zero,
    `Poincare4D.ActualSameGMarkedRadialGauge.MarkedCoordinateRadialGauge.tracking,
    `Poincare4D.ActualSameGMarkedRadialGauge.MarkedCoordinateRadialGauge.domain_valid,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus.source_valid,
    `Poincare4D.ActualSameGMarkedRadialGauge.normalGaugeVector]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  if seen.contains `Poincare4D.ActualSameGProtectedAmbientCollar.protected_cap_recognition then
    throwError "Wrong old G-chart cap recognition used for literal Gamma chart"
  if seen.contains `PartialDiffeomorph.exists_diffeomorph_family_extension then
    throwError "TOP radial ambient extension improperly uses infinity smooth family supplier"
  liftIO <| IO.println "LITERAL_GAMMA_TOP_NO_OLD_GCHART_RECOGNITION"
  let some ci := env.find?
      `Poincare4D.ActualMarkedRadialGaugeAmbient.markedGaugeAmbientTarget_holds
    | throwError "Missing producer"
  unless ci.type == mkConst
      `Poincare4D.ActualMarkedRadialGaugeAmbient.markedGaugeAmbientTarget do
    throwError "Changed exact frozen raw type"
  liftIO <| IO.println "SUPPLIED Poincare4D.ActualMarkedRadialGaugeAmbient.markedGaugeAmbientTarget_holds Poincare4D.ActualMarkedRadialGaugeAmbient.markedGaugeAmbientTarget"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
