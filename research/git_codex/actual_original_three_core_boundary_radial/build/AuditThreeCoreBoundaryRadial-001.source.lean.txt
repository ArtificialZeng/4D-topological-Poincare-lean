import OriginalThreeCoreBoundaryRadialMain
import Lean
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualOriginalThreeCoreBoundaryRadial
theorem checked_raw : threeCoreBoundaryRadialTarget := actual_three_core_boundary_radial
theorem checked_original_raw : originalThreeCoreBoundaryRadialTarget := actual_original_three_core_boundary_radial
end Poincare4D.ActualOriginalThreeCoreBoundaryRadial

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ThreeCoreBoundaryRadialTarget,`ThreeCoreRadialScalars,
    `ThreeCoreChartGeometry,`ActualThreeCoreBoundaryRadial,
    `OriginalThreeCoreBoundaryRadialMain,`AuditThreeCoreBoundaryRadial]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditThreeCoreBoundaryRadial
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
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.actual_three_core_boundary_radial,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.actual_original_three_core_boundary_radial]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.threeCoreBoundaryRadialTarget,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.originalThreeCoreBoundaryRadialTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.actual_three_core_boundary_radial_literal,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.actual_original_three_core_boundary_radial_literal]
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
  let required : Array Name := #[
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.threeCoreBoundaryRadialProperty_holds,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.actualBoundaryRadialHomotopy,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.radialPhysical_mem_lower,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.cutCore_point,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.coreAlpha_pos_lt_one,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.coreAlpha_square,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.radialSource,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.interiorParameters_core,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.factor_core,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.wholeCore_not_original_ends,
    `Poincare4D.OriginalSmoothSphereTubes.indexThreeChart,
    `Poincare4D.ActualOriginalHandleBoundary.corePairBoundary_sphere,
    `Poincare4D.ProperMorseHandleAttachment.handleCore_value,
    `Poincare4D.ProperMorseHandleAttachment.closedHandle_mem_target,
    `Poincare4D.CappedBoundary.boundary_eq_ends,
    `Poincare4D.AllStrataCommonCut.exists_cutFamily,
    `Poincare4D.AllStrataCommonCut.interiorParameters,
    `Poincare4D.CommonEndCutProducer.parameters,
    `Poincare4D.CommonEndCutProducer.factor]
  for n in required do
    unless seen.contains n do throwError "Missing genuine supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "SAME_ORIGINAL_THREE_CORE_BOUNDARY_TO_OLD_SAME_CHART_ATTACHING_SPHERE_HOMOTOPY_INSIDE_ACTUAL_LITERAL_LOWER_NO_ROTATION_ALL_TIMES_RADII_VALUES_BOTH_ENDS_RETAINED"
  liftIO <| IO.println "ORIGINAL_F_CONSUMER_CONSTRUCTS_T_NO_SUCCESSFUL_GEOMETRY_INPUT_NOT_NATIVE_GAP_FLOW_OR_TRUE_THREE_TO_TWO_INCIDENCE_OR_ORIGINAL_THEOREM_COMPLETION"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
