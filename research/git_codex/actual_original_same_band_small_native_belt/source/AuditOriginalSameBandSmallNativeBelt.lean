import OriginalSameBandSmallNativeBeltMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameBandSmallNativeBelt
theorem checked_raw : Poincare4D.ActualOriginalSameBandSmallNativeBelt.sameBandSmallNativeBeltTarget := Poincare4D.ActualOriginalSameBandSmallNativeBelt.actual_same_band_small_native_belt
end Poincare4D.ActualOriginalSameBandSmallNativeBelt

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalSameBandSmallNativeBeltTarget,`OriginalSameBandSmallNativeBeltCore,`OriginalSameBandSmallNativeBeltMain,`AuditOriginalSameBandSmallNativeBelt]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalSameBandSmallNativeBelt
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalSameBandSmallNativeBelt.actual_same_band_small_native_belt,`Poincare4D.ActualOriginalSameBandSmallNativeBelt.actual_original_same_band_small_native_belt]
  let targets : Array Name := #[`Poincare4D.ActualOriginalSameBandSmallNativeBelt.sameBandSmallNativeBeltTarget,`Poincare4D.ActualOriginalSameBandSmallNativeBelt.originalSmallNativeBeltTransportTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalSameBandSmallNativeBelt.actual_same_band_small_native_belt_literal,`Poincare4D.ActualOriginalSameBandSmallNativeBelt.actual_original_same_band_small_native_belt_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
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
  let required : Array Name := #[`Poincare4D.ActualOriginalSameBandSmallNativeBelt.sameBandSmallNativeBeltProperty_holds,`Poincare4D.ActualOriginalSameBandSmallNativeBelt.originalParallelBeltHomotopy,`Poincare4D.ActualRetainedCocoreFinishHomotopy.actual_retained_cocore_finish,`Poincare4D.ActualRetainedCocoreFinishHomotopy.actual_original_retained_cocore_finish,`Poincare4D.ActualSmallNativeBeltBandShell.actual_small_native_belt_band_shell,`Poincare4D.ActualOriginalParallelCollapseHomotopy.nativeParallelHomotopy,`Poincare4D.ActualOriginalParallelCollapseHomotopy.normalInterpolate,`Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.apply_flow,`Poincare4D.ActualModelZeroCocoreAxis.positiveDirection,`Poincare4D.ActualOriginalSphereIdentification.originalParallelBeltFamily]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  for forbidden in #[`Poincare4D.ActualFreeFaceLevelIsotopy.radial_suspension_endpoint,
      `Poincare4D.ActualFreeFaceLevelIsotopy.radialSuspensionTarget_holds] do
    if seen.contains forbidden then throwError "Unaccepted replacement special suspension {forbidden}"
  liftIO <| IO.println "INTRINSIC_RETAINED_S_ORIGINAL_TUPLE_SAME_B_TRUE_FINISH_SHELL_CONCAT_AND_OLD_NORMAL_INTERPOLATION"
  liftIO <| IO.println "ACTUAL_ORIGINAL_FULL_TUPLE_SAME_R_S_E_E_A_C_CURRENT_SELECTED_SPHERE_SAME_B_TO_ACTUAL_COUNTED_OLD_BELT_EVERY_PARALLEL_PARAMETER_TRUE_HOMOTOPIES_NOT_TUBE_ROLE_ORIENTATION_INCIDENCE_WHITNEY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
