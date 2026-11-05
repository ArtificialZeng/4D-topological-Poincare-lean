import NativeCoherentFamilyDegreeMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeCoherentFamilySigns.Gate
theorem checked_raw : Poincare4D.ActualNativeCoherentFamilySigns.nativeCoherentFamilyLocalTarget := Poincare4D.ActualNativeCoherentFamilySigns.actual_native_coherent_family_local
end Poincare4D.ActualNativeCoherentFamilySigns.Gate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeCoherentFamilyLocalTarget,`NativeCoherentFamilyLocalCore,`NativeCoherentFamilyLocalMain,`NativeCoherentFamilyDegreeTarget,`NativeCoherentFamilyDegreeCore,`NativeCoherentFamilyDegreeMain,`AuditNativeCoherentFamilySigns]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeCoherentFamilySigns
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
  let producers : Array Name := #[`Poincare4D.ActualNativeCoherentFamilySigns.actual_native_coherent_family_local,`Poincare4D.ActualNativeCoherentFamilySigns.actual_native_coherent_family_degree]
  let targets : Array Name := #[`Poincare4D.ActualNativeCoherentFamilySigns.nativeCoherentFamilyLocalTarget,`Poincare4D.ActualNativeCoherentFamilySigns.nativeCoherentFamilyDegreeTarget]
  let literals : Array Name := #[`Poincare4D.ActualNativeCoherentFamilySigns.actual_native_coherent_family_local_literal,`Poincare4D.ActualNativeCoherentFamilySigns.actual_native_coherent_family_degree_literal]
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
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial actual closure {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let provider : Name := match env.getModuleIdxFor? n with
          | some i => env.header.moduleNames[i.toNat]!
          | none => `AuditNativeCoherentFamilySigns
        let legitimate : Array (String × String) := #[
          ("Lean.Name.anonymous","Lean.Name.anonymous._override"),
          ("Lean.Name.str","Lean.Name.str._override"),
          ("Nat.repr","Nat.reprFast"),
          ("List.attachWith","_private.Init.Data.List.Attach.0.List.attachWithImpl"),
          ("Array.foldlM","Array.foldlMUnsafe")]
        unless legitimate.contains (n.toString,impl.toString) &&
            (provider.toString.startsWith "Init." || provider.toString.startsWith "Lean.") do
          throwError "Unaccepted implementedBy in actual closure {provider}: {n}: {impl}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {provider} {n} {impl}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[`Poincare4D.ActualNativeTubeUniformLocalThom.actual_native_tube_uniform_local_thom,
      `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_tube_role_coefficient,
      `Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeRoleCoefficient_of_Thom,
      `Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeRoleCoefficient_of_fixedNormalOrientation] do
    if seen.contains n then throwError "Family proof wraps arbitrary pair unit/global coefficient {n}"
  let some forget := env.find? `Poincare4D.ActualNativeCoherentFamilySigns.native_coherent_family_degree_forget_local
    | throwError "Missing exact whole-local-property preservation consumer"
  let expectedForget : Expr := .forallE .anonymous
    (mkConst `Poincare4D.ActualNativeCoherentFamilySigns.nativeCoherentFamilyDegreeTarget)
    (mkConst `Poincare4D.ActualNativeCoherentFamilySigns.nativeCoherentFamilyLocalTarget) .default
  unless (←liftTermElabM <| Meta.isDefEq forget.type expectedForget) do
    throwError "Changed whole-local-property preservation type"
  liftIO <| IO.println "TRUE_PER_TUBE_MU_DELTA_CHOICES_BEFORE_ALL_FAMILY_PAIRS_FULL_LOCAL_SOURCE_FIBRES_SAME_PHYSICAL_POINT_TRUE_SARD_INTERNAL_GLOBAL_SUM_AND_ALL_NORMAL_PARALLEL_SAME_UNITS"
  liftIO <| IO.println "EXACT_FULL_LOCAL_TARGET_FORGET_FROM_GLOBAL_TARGET_WITH_SAME_WITNESSES"
  let required : Array Name := #[`Poincare4D.ActualNativeCoherentFamilySigns.nativeCoherentFamilyLocalTarget_holds,`Poincare4D.ActualNativeCoherentFamilySigns.nativeCoherentFamilyDegreeTarget_holds,`Poincare4D.ActualNativeCoherentFamilySigns.actual_native_coherent_family_local,`Poincare4D.ActualNativeTubeUniformLocalThom.actual_native_local_homology_uniform_unit,`Poincare4D.ActualNativeTubeWholeOrientation.nativeTubeOutwardOrientationTarget_holds,`Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_normal_role_ratio,`Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_transverse_swap,`Poincare4D.ActualNativeTubeRoleCoefficient.exists_actual_finite_transverse_pair,`Poincare4D.ActualNativeTubeRoleSymmetry.actual_native_hit_exchange,`Poincare4D.ActualSphereFiniteLocalDegree.originalTubeFiniteLocalDegreeTarget_holds,`Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeSphere_eq_sliceMap]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["tube_incidence_parallel","exists_small_finite_transverse_parallel_slice"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "GENERIC_COHERENT_FAMILY_SIGNS_NOT_ORIGINAL_MATRIX_APPLICATION_ACTUAL_ZERO_PRESCRIBED_FRAME_DET_CASSON_CANCELLATION_ORIGINAL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
