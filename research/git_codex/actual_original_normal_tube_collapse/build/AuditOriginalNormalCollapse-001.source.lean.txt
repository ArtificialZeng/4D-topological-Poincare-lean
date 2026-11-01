import OriginalBandCollapseConsumer
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalNormalCollapseGate
theorem checked_raw : Poincare4D.ActualOriginalNormalTubeCollapse.originalNormalTubeCollapseTarget := Poincare4D.ActualOriginalNormalTubeCollapse.actual_original_normal_tube_collapse
end Poincare4D.ActualOriginalNormalCollapseGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalNormalCollapseTarget,`OpenProductCollapseCore,`NormalDiskSphereHomeomorph,`OriginalNormalCollapseGeometry,`OriginalCollapseSphereConsumer,`OriginalNormalCollapseMain,`OriginalBandCollapseConsumer,`AuditOriginalNormalCollapse]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalNormalCollapse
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalNormalTubeCollapse.actual_original_normal_tube_collapse]
  let targets : Array Name := #[`Poincare4D.ActualOriginalNormalTubeCollapse.originalNormalTubeCollapseTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalNormalTubeCollapse.actual_original_normal_tube_collapse_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[`Poincare4D.ActualOriginalNormalTubeCollapse.actual_original_band_collapse_consumer]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalNormalTubeCollapse.originalNormalTubeCollapseTarget_holds,`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_continuous,`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_preimage_compact,`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_preimage_finite,`Poincare4D.ActualOriginalNormalTubeCollapse.normalTubeCollapse_continuous,`Poincare4D.ActualOriginalNormalTubeCollapse.normalTubeCollapse_apply,`Poincare4D.ActualOriginalNormalTubeCollapse.normalTubeCollapse_infty_iff,`Poincare4D.ActualOriginalNormalTubeCollapse.normalTubeCollapse_fibre,`Poincare4D.ActualOriginalNormalTubeCollapse.normalCollapseRead_germ,`Poincare4D.ActualOriginalNormalTubeCollapse.normalCollapseRead_actual_jet,`Poincare4D.ActualOriginalNormalTubeCollapse.normalDiskOnePointSphere,`Poincare4D.ActualOriginalNormalTubeCollapse.normalBallPlaneHomeomorph,`Poincare4D.ActualOriginalNormalTubeCollapse.metric_original_slice_range,`Poincare4D.ActualOriginalNormalTubeCollapse.collapsedSheetMap,`Poincare4D.ActualOriginalNormalTubeCollapse.collapsedSphereMap,`Poincare4D.ActualOriginalNormalTubeCollapse.collapsedSphereMap_fibre,`Poincare4D.ActualOriginalNormalTubeCollapse.collapsedSphereMap_physical_intersection,`Poincare4D.ActualOriginalNormalTubeCollapse.original_collapsed_sphere_consumer,`Poincare4D.ActualOriginalNormalTubeCollapse.actual_original_band_collapse_consumer]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["ambientNormal_smoothAt","bandAttachingTube_zero_section","originalParallelBeltFamily","originalAttachingFamily"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_SAME_TUBE_GLOBAL_COLLAPSE_COMPLETE_FIBRES_SPHERE_MAP_ORIGINAL_BAND_AND_NATIVE_JETS_NOT_DEGREE_SIGNED_COUNT_VANISHING_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
