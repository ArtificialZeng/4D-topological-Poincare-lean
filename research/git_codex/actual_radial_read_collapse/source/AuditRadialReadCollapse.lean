import RadialReadCollapseMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRadialReadCollapseGate
theorem checked_raw : Poincare4D.ActualRadialReadCollapse.normalReadCollapseTarget := Poincare4D.ActualRadialReadCollapse.actual_normal_read_collapse
end Poincare4D.ActualRadialReadCollapseGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`RadialReadCollapseTarget,`RadialReadCollapseCore,`RadialReadCollapseMain,`AuditRadialReadCollapse]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditRadialReadCollapse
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
  let producers : Array Name := #[`Poincare4D.ActualRadialReadCollapse.actual_normal_read_collapse,`Poincare4D.ActualRadialReadCollapse.actual_radial_read_collapse,`Poincare4D.ActualRadialReadCollapse.actual_original_radial_read_collapse]
  let targets : Array Name := #[`Poincare4D.ActualRadialReadCollapse.normalReadCollapseTarget,`Poincare4D.ActualRadialReadCollapse.radialReadCollapseTarget,`Poincare4D.ActualRadialReadCollapse.originalRadialReadCollapseTarget]
  let literals : Array Name := #[`Poincare4D.ActualRadialReadCollapse.actual_normal_read_collapse_literal,`Poincare4D.ActualRadialReadCollapse.actual_radial_read_collapse_literal,`Poincare4D.ActualRadialReadCollapse.actual_original_radial_read_collapse_literal]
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
  let required : Array Name := #[`Poincare4D.ActualRadialReadCollapse.normalReadCollapseTarget_holds,`Poincare4D.ActualRadialReadCollapse.radialReadCollapseTarget_holds,`Poincare4D.ActualRadialReadCollapse.radialCollapseRead,`Poincare4D.ActualRadialReadCollapse.normalCoreIdentity,`Poincare4D.ActualRadialReadNormalProduct.actual_radial_read_normal_product,`Poincare4D.ActualRadialReadNormalProduct.actual_original_radial_read_normal_product,`Poincare4D.ActualFinalLevelChoiceHomology.actual_normalized_level_choice_homology,`Poincare4D.ActualFinalLevelChoiceHomology.actualFinalLevelChoice,`Poincare4D.ActualOriginalNormalTubeCollapse.normalTubeCollapse_apply,`Poincare4D.ActualOriginalNormalTubeCollapse.normalTubeCollapse_infty_iff,`Poincare4D.ActualOriginalNormalTubeCollapse.normalTubeCollapse_continuous,`DifferentialGeometry.Topology.integralSingularHomologyMap_homotopic,`DifferentialGeometry.Topology.integralSingularHomologyMap_comp]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #[]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "SAME_ORIGINAL_T_FULL_RADIAL_PACKET_WHOLE_NORMAL_COLLAPSE_IDENTITY_ALL_N_SAME_SOURCE_CLASS_NOT_ROLE_DEGREE_WHITNEY_DET_CASSON_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 3 LITERALS 3 STD3 {allowed}"
