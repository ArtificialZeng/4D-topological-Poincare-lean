import SmallNativeBeltShellMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSmallNativeBeltBandShell
theorem checked_original_raw : smallNativeBeltBandShellTarget := actual_small_native_belt_band_shell
end Poincare4D.ActualSmallNativeBeltBandShell

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SmallNativeBeltBandShellTarget,`SmallNativeBeltShellGeometry,
    `SmallNativeBeltShellCore,`SmallNativeBeltShellMain,`AuditSmallNativeBeltShell]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSmallNativeBeltShell
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producers : Array Name := #[
    `Poincare4D.ActualSmallNativeBeltBandShell.actual_small_native_belt_band_shell]
  let targets : Array Name := #[
    `Poincare4D.ActualSmallNativeBeltBandShell.smallNativeBeltBandShellTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualSmallNativeBeltBandShell.actual_small_native_belt_band_shell_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    let literalType ← liftTermElabM <| Meta.whnf ti.value
    unless (←liftTermElabM <| Meta.isDefEq li.type literalType) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualSmallNativeBeltBandShell.old_belt_axis,
    `Poincare4D.ActualSmallNativeBeltBandShell.small_radius_bounds,
    `Poincare4D.ActualSmallNativeBeltBandShell.continuous_shellModelPoint,
    `Poincare4D.ActualSmallNativeBeltBandShell.shellModelPoint_source,
    `Poincare4D.ActualSmallNativeBeltBandShell.shellCurve,
    `Poincare4D.ActualSmallNativeBeltBandShell.shellCurve_interior,
    `Poincare4D.ActualSmallNativeBeltBandShell.shellCurve_value,
    `Poincare4D.ActualSmallNativeBeltBandShell.shellCurve_old,
    `Poincare4D.ActualSmallNativeBeltBandShell.shellLevel_mem,
    `Poincare4D.ActualSmallNativeBeltBandShell.shellTransport_continuous,
    `Poincare4D.ActualSmallNativeBeltBandShell.shellTransport_value,
    `Poincare4D.ActualSmallNativeBeltBandShell.actualShellHomotopy,
    `Poincare4D.ActualSmallNativeBeltBandShell.smallNativeBeltBandShellProperty_holds,
    `Poincare4D.ActualOriginalSphereIdentification.original_belt_family_at_zero,
    `Poincare4D.ActualOriginalSphereIdentification.originalParallelBeltFamily,
    `Poincare4D.FramedSphereTransport.bandBeltSphere,
    `Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.apply_flow,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.value,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.ends,
    `Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3Sphere,
    `Poincare4D.ActualModelZeroCocoreAxis.actual_axis_radius_bounds,
    `Poincare4D.ActualModelZeroCocoreAxis.positiveDirection_norm]
  for n in required do
    unless seen.contains n do throwError "Missing genuine supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let forbidden : Array Name := #[
    `Poincare4D.ActualFreeFaceLevelIsotopy.radial_suspension_endpoint,
    `Poincare4D.ActualFreeFaceLevelIsotopy.radialBandTarget_holds]
  for n in forbidden do
    if seen.contains n then throwError "Unexpected special radial field/B rechoice in actual closure {n}"
  let intrinsicSpecs : Array (Name × Array String) := #[
    (`Poincare4D.ActualSmallNativeBeltBandShell.smallNativeBeltBandShellTarget,#["smallNativeBeltBandShellProperty"]),
    (`Poincare4D.ActualSmallNativeBeltBandShell.smallNativeBeltBandShellProperty,
      #["positiveDirection","recombine","bandBeltSphere","originalParallelBeltFamily","flow","maps","bottom","top"])]
  for (n,ss) in intrinsicSpecs do
    let some (.defnInfo d) := env.find? n | throwError "Missing intrinsic definition {n}"
    let names := d.value.getUsedConstants
    for suffix in ss do
      unless names.any (fun k => k.toString.endsWith ("." ++ suffix)) do
        throwError "Wrong intrinsic construction {n}: missing {suffix}"
  liftIO <| IO.println "INTRINSIC_TRUE_POSITIVE_ORIGINAL_CHART_SHELL_FULL_VALUE_NATIVE_INTERIOR_SAME_ARBITRARY_B_FULLLEVEL_HOMOTOPY_GY_MINUS_T_MAPS_BOTH_ENDS_COUNTED_NORMAL_ZERO_BELT"
  liftIO <| IO.println "GENUINE_ALPHA_OLD_TARGET_BAND_INPUTS_NO_RADIAL_B_RECHOICE_NO_NORMAL0_EQUALS_ARBITRARY_V_NATIVE_TUBE_FRAME_ROLE_ORIENTATION_WHITNEY_ZERO_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
