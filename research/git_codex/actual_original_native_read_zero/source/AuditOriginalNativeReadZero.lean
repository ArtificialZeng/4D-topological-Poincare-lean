import OriginalNativeReadZeroMain
import OriginalOrientationReusePreflight
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalNativeReadZero.Gate
theorem checked_raw : Poincare4D.ActualOriginalNativeReadZero.originalNativeReadZeroTarget := Poincare4D.ActualOriginalNativeReadZero.actual_original_native_read_zero
end Poincare4D.ActualOriginalNativeReadZero.Gate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalNativeReadZeroTarget,`OriginalNativeReadZeroSource,`OriginalNativeReadZeroCore,`OriginalNativeReadZeroMain,`OriginalOrientationReuseIntervalTangent,`OriginalOrientationReuseSplitInduced,`OriginalOrientationReuseAmbientSplit,`OriginalOrientationReuseCapped,`OriginalOrientationReuseMain,`OriginalOrientationReuseConsumers,`OriginalOrientationReuseOriginal,`AuditOriginalNativeReadZero]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalNativeReadZero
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
  unless env.header.moduleNames.contains `OriginalOrientationReusePreflight do
    throwError "Missing actual declaration-free reuse preflight module"
  liftIO <| IO.println "PREFLIGHT_MODULE_PRESENT OriginalOrientationReusePreflight"
  let producers : Array Name := #[`Poincare4D.ActualOriginalNativeReadZero.actual_original_native_read_zero]
  let targets : Array Name := #[`Poincare4D.ActualOriginalNativeReadZero.originalNativeReadZeroTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalNativeReadZero.actual_original_native_read_zero_literal]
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
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if let some imp := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {n} {imp}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualOriginalNativeReadZero.originalNativeReadZeroTarget_holds,`Poincare4D.ActualOriginalNativeReadZero.nativeOriginalReadZero_of_sameStage,`Poincare4D.ActualOriginalNativeReadZero.actual_metric_sphere_inverse_same_original,`Poincare4D.ActualOriginalNativeReadZero.actual_native_three_zero_slice,`Poincare4D.ActualAdjacentRadialReadClass.actual_original_adjacent_radial_native_read,`Poincare4D.ActualNativeTubeRoleReadZero.actual_native_tube_role_read_zero,`Poincare4D.ActualRadialNativeSourceIdentity.actual_native_three_inverse_source_identity,`Poincare4D.ActualRadialNativeSourceIdentity.actual_radial_zero_source_identity]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["original_puncture_simply_connected","exists_actual_full_level_orientation_of_simply_connected","actual_small_native_belt_band_shell","tube_incidence_parallel","collapseHomotopy","euclideanSphereDegree_eq_of_homotopy","original_selected_family_sheet_identities","cellBoundary3Sphere","cellSphereDiffeomorph","actual_native_tube_integral_degree","actual_native_tube_role_coefficient"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "SAME_ORIGINAL_REALIZATION_COMPLETE_TWO_STAGES_NATIVE3_AND_RADIAL_READ_PACKET_ACTUAL_ALL_NORMAL_ZERO_IFF_ONLY_NO_ACTUAL_VANISHING_UNIT_C2_BASIS_WHITNEY_DET_CASSON_CANCELLATION_ORIGINAL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
